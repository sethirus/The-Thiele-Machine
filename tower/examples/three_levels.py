"""Three levels over two inputs.

inputs   numbers, wanted
level 0  "numbers are sorted", "no number missing"
level 1  "list is good"
level 2  "report may say checked"
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from engine import Engine, Unsettled  # noqa: E402


def numbers_are_sorted(numbers):
    if numbers != sorted(numbers):
        return (False, "numbers out of order")
    return (True, "%d numbers in order" % len(numbers))


def no_number_missing(numbers, wanted):
    first, last = wanted
    missing = [n for n in range(first, last + 1) if n not in numbers]
    if missing:
        return (False, "missing %s" % missing)
    return (True, "all of %d to %d present" % (first, last))


def list_is_good(sorted_note, missing_note):
    return (True, "%s; %s" % (sorted_note, missing_note))


def report_may_say_checked(note):
    return (True, "checked (%s)" % note)


POINTS = ["numbers are sorted", "no number missing", "list is good", "report may say checked"]
TOP = POINTS[-1]


def show(engine, title):
    print("")
    print("== " + title)
    print(engine.report_text())
    print(engine.bill_text())
    print("check runs: " + ", ".join("%s %d" % (name, engine.runs(name)) for name in POINTS))


def main():
    engine = Engine()
    engine.input("numbers", [1, 2, 3, 4, 5])
    engine.input("wanted", (1, 5))
    engine.point("numbers are sorted", 0, ["numbers"], check=numbers_are_sorted)
    engine.point("no number missing", 0, ["numbers", "wanted"], check=no_number_missing)
    engine.point("list is good", 1, ["numbers are sorted", "no number missing"], check=list_is_good)
    engine.point("report may say checked", 2, ["list is good"], check=report_may_say_checked)

    print("a move made too early: " + repr(engine.attempt(TOP)))
    print("first run: " + engine.settle(TOP).value)
    show(engine, "after the first run")

    engine.write("wanted", (2, 5))
    show(engine, "after writing wanted = (2, 5), before running again")
    print("")
    print("second run: " + engine.settle(TOP).value)
    show(engine, "after the second run (numbers are sorted was not run again)")

    engine.write("numbers", [1, 3, 2, 4, 5])
    print("")
    try:
        engine.settle(TOP)
    except Unsettled as stopped:
        print("third run, numbers out of order: " + str(stopped))
        print("stopped by: " + repr(stopped.result))
    show(engine, "after the third run")
    print("all shut: %s" % engine.all_shut())


if __name__ == "__main__":
    main()
