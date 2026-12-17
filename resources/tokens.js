// GitHub light palette. Positions are UTF-16 offsets, just like QTextCursor.
var tokenize = (function () {
    var colors = Object.create(null);
    function group(rgb, types) {
        types.split(" ").forEach(function (key) { colors[key] = rgb; });
    }
    group(0x6e7781, "comment prolog doctype shebang hashbang");
    group(0xcf222e, "keyword operator important deleted control directive macro");
    group(0x0a3069, "string char regex url attr-value string-literal heredoc-string");
    group(0x8250df, "function function-variable class-name namespace selector builtin command");
    group(0x0550ae, "number boolean constant symbol property attr-name parameter environment");
    group(0x953800, "variable interpolation placeholder option");
    group(0x116329, "tag inserted");
    return function (language, code) {
        var grammar = Prism.languages[language];
        var result = [], offset = 0;
        function visit(token, inherited) {
            if (typeof token === "string") {
                if (inherited && token.length) result.push(offset, token.length, inherited);
                offset += token.length;
            } else if (Array.isArray(token)) {
                token.forEach(function (child) { visit(child, inherited); });
            } else {
                visit(token.content, colors[token.type] || colors[token.alias] || inherited);
            }
        }
        visit(Prism.tokenize(code, grammar), 0);
        return JSON.stringify(result);
    };
}());
