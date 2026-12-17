"""Replay versioned cache designs and the difference between invalidation and value keys."""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import sys

if __package__:
    from .verify import check_files
else:
    from verify import check_files

OLD = "python/cpython", "b494f5935c92951e75597bfe1c8b1f3112fec270"
NEW = "python/cpython", "0fb18b02c8ad56299d6a2910be0bab8ad601ef24"
SOURCES = {
    "dictionary": (*OLD, "Objects/dictobject.c", {
        247: "uint64_t pydict_global_version", 249: "++pydict_global_version",
        1141: "me_value = value", 1143: "ma_version_tag = DICT_NEXT_VERSION()"}),
    "guard": ("python/peps", "28335deee7de38c3aca2e76054e42355fc751917",
              "peps/pep-0509.rst", {4: "Superseded", 291: "wrapped to", 294: "guard can succeed",
                                   295: "dictionary key was modified", 296: "2 ** 64"}),
    "recycle": (*OLD, "Objects/typeobject.c", {
        231: "entry->version = 0", 240: "entry->value = NULL", 244: "PyType_Modified",
        420: "next_version_tag++", 423: "tp_version_tag == 0", 425: "type_cache_clear(cache, 1)",
        426: "return 0"}),
    "flag": (*NEW, "Include/object.h", {532: "Py_TPFLAGS_VALID_VERSION_TAG  (1UL << 19)"}),
    "type": (*NEW, "Objects/typeobject.c", {
        760: "PyType_Modified(PyTypeObject *type)",
        884: "assign_version_tag(PyInterpreterState *interp, PyTypeObject *type)",
        792: "PyType_Modified(subclass)", 814: "~Py_TPFLAGS_VALID_VERSION_TAG",
        815: "tp_version_tag = 0", 891: "Py_TPFLAGS_VALID_VERSION_TAG", 892: "return 1",
        900: "NEXT_GLOBAL_VERSION_TAG >", 909: "NEXT_VERSION_TAG(interp) == 0",
        911: "return 0", 913: "NEXT_VERSION_TAG(interp)++", 924: "Py_TPFLAGS_VALID_VERSION_TAG",
        4728: "entry->version == type->tp_version_tag", 4729: "entry->name == name",
        4741: "find_name_in_mro", 4758: "assign_version_tag", 4761: "entry->version =",
        4762: "entry->value = res", 4930: "GenericSetAttrWithDict", 4937: "PyType_Modified"}),
    "value": (*NEW, "Modules/_functoolsmodule.c", {
        896: "lru_cache_make_key", 904: "GetItem_KnownHash", 909: "return result",
        916: "PyObject_Call", 921: "SetItem_KnownHash", 1184: "maxsize_O == Py_None",
        1185: "infinite_lru_cache_wrapper"}),
}


def sources(online=False):
    check_files(json.loads(Path(__file__).with_suffix(".json").read_text()), online, SOURCES)


def boundaries():
    # Match the branches for one fresh, ready heap type with valid bases.
    # Test arithmetic at the last unsigned value without mutating a live VM.
    for width in (2, 8, 32, 64):
        size = 1 << width
        first = 1
        if any(((first + n) % size == first) != (n % size == 0)
               for n in (1, size - 1, size, size + 1, 2 * size)):
            raise ValueError("unsigned counter")
        old, new = size - 1, size - 1
        observations = []
        for _ in range(3):
            old_tag = old
            old = (old + 1) % size
            new_tag = new
            if new:
                new = (new + 1) % size
            observations.append((old_tag or "clear", new_tag or "decline"))
        if observations != [(size - 1, size - 1), ("clear", "decline"), (1, "decline")]:
            raise ValueError("type tag exhaustion")


def live():
    class Parent:
        value = 4

    class Child(Parent):
        pass

    def flags():
        return tuple(bool(t.__flags__ & (1 << 19)) for t in (Parent, Child))

    calls = []

    @lru_cache(maxsize=None)
    def even(x):
        calls.append(x)
        return x % 2 == 0

    obj = Child()
    trace = []
    for x in (4, 5, 4, 4):
        Parent.value = x
        before = flags()
        actual = obj.value
        after = flags()
        trace.append((before, actual, after, even(actual)))
    if calls != [4, 5] or even.cache_info() != (2, 2, None, 2):
        raise ValueError("unexpected reuse by argument")
    if [(v, b) for _, v, _, b in trace] != [(4, True), (5, False), (4, True), (4, True)]:
        raise ValueError("wrong result after replacement")
    if sys.implementation.name != "cpython" or sys.version_info[:2] != (3, 12):
        raise RuntimeError("Use CPython 3.12 for the version flag experiment")
    if any(before != (False, False) or after != (True, True)
           for before, _, after, _ in trace):
        raise ValueError("version flags disagree with CPython 3.12")
    return trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    sources(parser.parse_args().online)
    boundaries()
    print(sys.version, live())
    print("L-56b")
