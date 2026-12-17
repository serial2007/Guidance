"""Verify the application icon in a native or cross-built PE executable."""
from pathlib import Path
import struct
import sys


exe, ico = (Path(name).read_bytes() for name in sys.argv[1:])
pe, = struct.unpack_from("<I", exe, 60)
assert exe[pe:pe+4] == b"PE\0\0"
sections, = struct.unpack_from("<H", exe, pe+6)
optional_size, = struct.unpack_from("<H", exe, pe+20)
for i in range(sections):
    offset = pe + 24 + optional_size + i*40
    if exe[offset:offset+8].rstrip(b"\0") == b".rsrc":
        base, size, start = struct.unpack_from("<III", exe, offset+12)
        resources = exe[start:start+size]
        break
else:
    raise AssertionError("No Windows resources")


def resource(kind, ident):
    directory = 0
    for key in (kind, ident, None):
        named, numbered = struct.unpack_from("<HH", resources, directory+12)
        for i in range(named+numbered):
            name, value = struct.unpack_from("<II", resources, directory+16+i*8)
            if key is None or name == key:
                directory = value & 0x7fffffff
                break
        else:
            raise AssertionError(f"Missing resource {kind}/{ident}")
    rva, length = struct.unpack_from("<II", resources, directory)
    return resources[rva-base:rva-base+length]


group = resource(14, 1)  # RT_GROUP_ICON
assert group[:6] == ico[:6]
sizes = set()
for index in range(int.from_bytes(group[4:6], "little")):
    record = 6 + index*14
    ident, = struct.unpack_from("<H", group, record+12)
    entry = 6 + index*16
    length, pos = struct.unpack_from("<II", ico, entry+8)
    assert group[record:record+2] == ico[entry:entry+2]
    assert resource(3, ident) == ico[pos:pos+length]  # RT_ICON
    sizes.add(group[record] or 256)
assert {16, 24, 32, 48, 64, 128, 256} <= sizes
print("KWrite icon:", sorted(sizes))
