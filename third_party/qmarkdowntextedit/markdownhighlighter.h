/*
 * MIT License
 *
 * Copyright (c) 2014-2026 Patrizio Bekerle -- <patrizio@bekerle.com>
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy
 * of this software and associated documentation files (the "Software"), to deal
 * in the Software without restriction, including without limitation the rights
 * to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
 * copies of the Software, and to permit persons to whom the Software is
 * furnished to do so, subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in
 * all copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 * AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 * OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
 * SOFTWARE.
 *
 * QPlainTextEdit Markdown highlighter
 */

#pragma once

#include <QColor>
#include <QRegularExpression>
#include <QSyntaxHighlighter>
#include <QTextCharFormat>
#include <QTextCursor>
#include <functional>

#ifdef QT_QUICK_LIB
#include <QQuickTextDocument>
#endif

QT_BEGIN_NAMESPACE
class QTextDocument;

QT_END_NAMESPACE

class MarkdownHighlighter : public QSyntaxHighlighter {
    Q_OBJECT

#ifdef QT_QUICK_LIB
    Q_PROPERTY(QQuickTextDocument *textDocument READ textDocument WRITE
                   setTextDocument NOTIFY textDocumentChanged)

    QQuickTextDocument *m_quickDocument = nullptr;

   signals:
    void textDocumentChanged();

   public:
    inline QQuickTextDocument *textDocument() const { return m_quickDocument; };
    void setTextDocument(QQuickTextDocument *textDocument) {
        if (!textDocument) return;
        m_quickDocument = textDocument;
        setDocument(m_quickDocument->textDocument());
        Q_EMIT textDocumentChanged();
    };
#endif

   public:
    enum HighlightingOption {
        None = 0,
        FullyHighlightedBlockQuote = 0x01,
        Underline = 0x02
    };
    Q_DECLARE_FLAGS(HighlightingOptions, HighlightingOption)

    MarkdownHighlighter(
        QTextDocument *parent = nullptr,
        HighlightingOptions highlightingOptions = HighlightingOption::None);

    // Stop Qt's state propagation at the first unprocessed paragraph.
    // A cursor follows insertions and deletions during a staged load.
    void setPendingStart(const QTextCursor &cursor) { _pendingStart = cursor; }
    // The previous block can belong to a stale, offscreen generation.
    // Supply its logical state without mutating it or running a full pass.
    void beginWindow(int firstRow, int previousState, int opener, bool continuesIndent,
                     std::function<quint8(int)> following) {
        _following = std::move(following);
        _windowFirst = firstRow;
        _windowIndent = continuesIndent;
        _windowPrevious = previousState;
        _windowOpener = opener;
        _dirtyTextBlocks.clear();
    }
    void endWindow() {
        _following = {};
        _windowFirst = -1;
        _windowRows.clear();
    }

    QColor codeBlockBackgroundColor() const {
        const QBrush brush = _formats.value(CodeBlock).background();

        if (!brush.isOpaque()) {
            return QColor(Qt::transparent);
        }

        return brush.color();
    }

    static constexpr inline bool isOctal(const char c) {
        return (c >= '0' && c <= '7');
    }
    static constexpr inline bool isHex(const char c) {
        return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') ||
               (c >= 'A' && c <= 'F');
    }
    static int nativeFenceState(const QString &opener);
    static int atxDepth(const QString &text);
    static int listMarkerEnd(const QString &text, int first);
    // Five independent delimiters. For each one the search to the
    // right either finds a closer, stops, or continues into the suffix.
    struct Closers {
        quint8 found = 0, pass = 31;
        constexpr quint8 apply(quint8 suffix) const { return found | (pass & suffix); }
        constexpr Closers operator+(Closers other) const {
            return {apply(other.found), quint8(pass & other.pass)};
        }
    };
    // The output bit can depend on both the incoming emphasis and on
    // whether a matching delimiter exists to the right of this range.
    struct Spans {
        quint8 off = 0, on = 31, offClosed = 0, onClosed = 31;
        constexpr quint8 apply(quint8 previous, quint8 future) const {
            return (~previous & ((~future & off) | (future & offClosed))) |
                   (previous & ((~future & on) | (future & onClosed)));
        }
        constexpr Spans then(Spans b, Closers right) const {
            return {b.apply(apply(0, right.found), 0), b.apply(apply(31, right.found), 0),
                    b.apply(apply(0, right.apply(31)), 31), b.apply(apply(31, right.apply(31)), 31)};
        }
        constexpr bool operator!=(Spans b) const {
            return off != b.off || on != b.on || offClosed != b.offClosed || onClosed != b.onClosed;
        }
    };
    static void scanSpans(const QString &text, Closers &right, Spans &spans,
                          const MarkdownHighlighter *inlineTokens = nullptr);
    static constexpr int continuation(int mask) { return encodeMultilineInlineState(mask); }
    static bool isParagraph(const QString &text);
    static bool indentedList(const QString &trimmed);
    static constexpr inline bool isCodeBlock(const int state) {
        return state == MarkdownHighlighter::CodeBlock ||
               state == MarkdownHighlighter::CodeBlockTilde ||
               state == MarkdownHighlighter::CodeBlockComment ||
               state == MarkdownHighlighter::CodeBlockTildeComment ||
               state >= MarkdownHighlighter::CodeCpp;
    }
    static constexpr inline bool isCodeBlockEnd(const int state) {
        return state == MarkdownHighlighter::CodeBlockEnd ||
               state == MarkdownHighlighter::CodeBlockTildeEnd;
    }
    static constexpr inline bool isHeading(const int state) {
        return state >= H1 && state <= H6;
    }

    enum class RangeType { CodeSpan, Emphasis, Link };
    static constexpr int ImageSource = QTextFormat::UserProperty + 0x494d;

    QPair<int, int> findPositionInRanges(MarkdownHighlighter::RangeType type,
                                         int blockNum, int pos) const;
    bool isPosInACodeSpan(int blockNumber, int position) const;
    static bool isAutoLink(const QString &content);
    static int htmlTagEnd(const QString &text, int start);
    bool isPosInALink(int blockNumber, int position) const;
    QPair<int, int> getSpanRange(RangeType rangeType, int blockNumber,
                                 int position) const;

    // we used some predefined numbers here to be compatible with
    // the peg-Markdown parser
    enum HighlighterState {
        NoState = -1,
        Link = 0,
        Image = 3,
        CodeBlock,
        CodeBlockComment,
        Italic = 7,
        Bold,
        List,
        Comment = 11,
        H1,
        H2,
        H3,
        H4,
        H5,
        H6,
        BlockQuote,
        HorizontalRule = 21,
        Table,
        InlineCodeBlock,
        MaskedSyntax,
        CurrentLineBackgroundColor,
        BrokenLink,
        FrontmatterBlock,
        TrailingSpace,
        CheckBoxUnChecked,
        CheckBoxChecked,
        StUnderline,
        WikiLink = 32,
        WikiLinkBroken,
        LinkInternal,
        Whitespace = 35,

        // code highlighting
        CodeKeyWord = 1000,
        CodeString = 1001,
        CodeComment = 1002,
        CodeType = 1003,
        CodeOther = 1004,
        CodeNumLiteral = 1005,
        CodeBuiltIn = 1006,

        // internal
        CodeBlockIndented = 96,
        CodeBlockTildeEnd = 97,
        CodeBlockTilde = 98,
        CodeBlockTildeComment,
        CodeBlockEnd = 100,
        HeadlineEnd,
        FrontmatterBlockEnd,

        // languages
        /*********
         * When adding a language make sure that its value is a multiple of 2
         * This is because we use the next number as comment for that language
         * In case the language doesn't support multiline comments in the
         * traditional C++ sense, leave the next value empty. Otherwise mark the
         * next value as comment for that language. e.g CodeCpp = 200
         * CodeCppComment = 201
         */
        CodeCpp = 200,
        CodeCppComment = 201,
        CodeJs = 202,
        CodeJsComment = 203,
        CodeC = 204,
        CodeCComment = 205,
        CodeBash = 206,
        CodePHP = 208,
        CodePHPComment = 209,
        CodeQML = 210,
        CodeQMLComment = 211,
        CodePython = 212,
        CodeRust = 214,
        CodeRustComment = 215,
        CodeJava = 216,
        CodeJavaComment = 217,
        CodeCSharp = 218,
        CodeCSharpComment = 219,
        CodeGo = 220,
        CodeGoComment = 221,
        CodeV = 222,
        CodeVComment = 223,
        CodeSQL = 224,
        CodeSQLComment = 225,
        CodeJSON = 226,
        CodeXML = 228,
        CodeCSS = 230,
        CodeCSSComment = 231,
        CodeTypeScript = 232,
        CodeTypeScriptComment = 233,
        CodeYAML = 234,
        CodeINI = 236,
        CodeTaggerScript = 238,
        CodeVex = 240,
        CodeVexComment = 241,
        CodeCMake = 242,
        CodeMake = 244,
        CodeNix = 246,
        CodeForth = 248,
        CodeForthComment = 249,
        CodeSystemVerilog = 250,
        CodeSystemVerilogComment = 251,
        CodeGDScript = 252,
        CodeTOML = 254,
        CodeTOMLString = 255,
        CodeConsole = 256,
        CodeR = 258,
        CodeVHDL = 260,
        CodeVHDLComment = 261
    };
    Q_ENUM(HighlighterState)

    void setTextFormats(
        QHash<HighlighterState, QTextCharFormat> formats);
    void setTextFormat(HighlighterState state, QTextCharFormat format);
    void clearDirtyBlocks();
    void setHighlightingOptions(const HighlightingOptions options);
    void initHighlightingRules();

    void setHideFormattingSyntax(bool hide);
    void setMarkdownHighlightingEnabled(bool enabled);
    void setSourceContrast(bool enabled) { _sourceContrast = enabled; }
    void setMultilineInlineHighlightingEnabled(bool enabled);
    void setWhitespaceMarkerHighlighting(bool enabled, const QColor &color);
    void setCurrentCursorBlockNumber(int blockNumber);
    int currentCursorBlockNumber() const { return _currentCursorBlockNumber; }
    bool hideFormattingSyntax() const { return _hideFormattingSyntax; }

   Q_SIGNALS:
    void highlightingFinished();

   protected Q_SLOTS:
    void timerTick();

   public:
    void refreshTextFormats(double defaultFontSize) {
        initTextFormats(defaultFontSize);
    }

   protected:
    struct HighlightingRule {
        explicit HighlightingRule(const HighlighterState state_)
            : state(state_) {}
        HighlightingRule() = default;

        QRegularExpression pattern;
        QString shouldContain;
        HighlighterState state = NoState;
        uint8_t capturingGroup = 0;
        uint8_t maskedGroup = 0;
    };
    struct InlineRange {
        int begin;
        int end;
        RangeType type;
        InlineRange() = default;
        InlineRange(int begin_, int end_, RangeType type_)
            : begin{begin_}, end{end_}, type{type_} {}
    };

    enum MultilineInlineState {
        MultilineEmphasisAsterisk = 0x01,
        MultilineStrongAsterisk = 0x02,
        MultilineEmphasisUnderscore = 0x04,
        MultilineStrongUnderscore = 0x08,
        MultilineStrikeout = 0x10
    };

    // Keep continuation states below internal code-block states so existing
    // block-state consumers continue to treat them as prose.
    static constexpr int multilineInlineStateOffset = 40;

    static constexpr int multilineInlineState(const int state) {
        return state > multilineInlineStateOffset &&
                       state <= multilineInlineStateOffset + 0x1f
                   ? state - multilineInlineStateOffset
                   : 0;
    }

    static constexpr int encodeMultilineInlineState(const int state) {
        return state == 0 ? NoState : multilineInlineStateOffset + state;
    }

    static constexpr int baseBlockState(const int state) {
        return multilineInlineState(state) == 0 ? state : NoState;
    }

    void highlightBlock(const QString &text) override;

    void initTextFormats(double defaultFontSize = 12);

    static void initCodeLangs();

    void highlightMarkdown(const QString &text);
    void highlightWhitespaceMarkers(const QString &text);
    void applyMonoCjkFormats(const QString &text);

    void formatAndMaskRemaining(int formatBegin, int formatLength,
                                int beginningText, int endText,
                                const QTextCharFormat &format);

    /******************************
     *  BLOCK LEVEL FUNCTIONS
     ******************************/

    void highlightHeadline(const QString &text);

    void highlightSubHeadline(const QString &text, HighlighterState state);

    void highlightAdditionalRules(const QVector<HighlightingRule> &rules,
                                  const QString &text);

    void highlightFrontmatterBlock(const QString &text);

    void highlightCommentBlock(const QString &text);

    void highlightThematicBreak(const QString &text);

    void highlightLists(const QString &text);

    void highlightCheckbox(const QString &text, int curPos);

    /******************************
     *  INLINE FUNCTIONS
     ******************************/

    void highlightInlineRules(const QString &text);
    void highlightHtmlTags(const QString &text);

    int highlightInlineSpans(const QString &text, int currentPos,
                             const QChar c);

    void highlightMultilineInlineSpans(const QString &text);

    bool hasMultilineInlineCloser(QChar marker, int delimiterLength,
                                  int start) const;

    void applyMultilineInlineFormat(int start, int length, int state);

    void highlightEmAndStrong(const QString &text, const int pos);

    Q_REQUIRED_RESULT int highlightInlineComment(const QString &text, int pos);

    int highlightLinkOrImage(const QString &text, int startIndex);

    void setHeadingStyles(MarkdownHighlighter::HighlighterState rule,
                          const QRegularExpressionMatch &match,
                          const int capturedGroup);

    /******************************
     *  CODE HIGHLIGHTING FUNCTIONS
     ******************************/

    void highlightIndentedCodeBlock(const QString &text);

    void highlightCodeFence(const QString &text);

    void highlightCodeBlock(const QString &text,
                            const QString &opener = QStringLiteral("```"));

    void highlightSyntax(const QString &text);

    void consoleHighlighter(const QString &text, QChar &comment,
                            int &startIndex);

    Q_REQUIRED_RESULT int highlightNumericLiterals(const QString &text, int i);

    Q_REQUIRED_RESULT int highlightStringLiterals(QChar strType,
                                                  const QString &text, int i);

    void ymlHighlighter(const QString &text);

    void iniHighlighter(const QString &text);

    void cssHighlighter(const QString &text);

    void xmlHighlighter(const QString &text);

    void makeHighlighter(const QString &text);

    void forthHighlighter(const QString &text);
    void taggerScriptHighlighter(const QString &text);

    void gdscriptHighlighter(const QString &text);
    void sqlHighlighter(const QString &text);
    void tomlHighlighter(const QString &text);
    void shellHighlighter(const QString &text);
    void verilogHighlighter(const QString &text);
    void vhdlHighlighter(const QString &text);

    void addDirtyBlock(const QTextBlock &block);

    void reHighlightDirtyBlocks();

    // Same-frame memo only. Values are logical ranks, never Qt layouts.
    QHash<QString, int> _windowRows;
    bool _windowIndent = false;
    std::function<quint8(int)> _following;
    int _windowFirst = -1, _windowPrevious = NoState, _windowOpener = -1;
    int incomingState() const {
        return _windowFirst >= 0 && currentBlock().blockNumber() == _windowFirst
            ? _windowPrevious : previousBlockState();
    }
    QTextCursor _pendingStart;
    bool _highlightingFinished = false;
    HighlightingOptions _highlightingOptions;
    QTimer *_timer;
    QVector<QTextBlock> _dirtyTextBlocks;
    QVector<QPair<int, int>> _linkRanges;

    QHash<int, QVector<InlineRange>> _ranges;

    QTextCharFormat currentMaskedFormat() const;
    QTextCharFormat codeCommentFormat() const {
        auto fmt = _formats.value(CodeComment);
        if (_sourceContrast)
            fmt.setForeground(_formats.value(Comment).foreground());
        return fmt;
    }
    bool isHidingForCurrentBlock() const;

    QVector<HighlightingRule> _highlightingRules;
    QHash<HighlighterState, QTextCharFormat> _formats;
    static QHash<QString, HighlighterState> _langStringToEnum;
    static constexpr int tildeOffset = 300;

    int _currentCursorBlockNumber = -1;
    bool _hideFormattingSyntax = false;
    bool _markdownHighlightingEnabled = true;
    bool _sourceContrast = false;
    bool _multilineInlineHighlightingEnabled = true;
    bool _whitespaceMarkerHighlightingEnabled = false;
    QColor _whitespaceMarkerColor;
};
