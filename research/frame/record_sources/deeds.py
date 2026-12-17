"""Claim 22. Check the act and three Government Code sections."""
import argparse
import json

if __package__:
    from .verify import HERE, ROOT, check_files
else:
    from verify import HERE, ROOT, check_files

BHO = "legislation/legislation-bho-to-clml", "17c3460042ea0d8418950f7b1df169af0e235239"
CA = "lexifina/united-states-california-law", "fb7bcb449aa701b5f12ea82b204c4e9d1b9f572c"
TEXTS = {
    "46415.xml": (*BHO, "data/pubid-352/46415.xml", {
        4: "William and Mary, 1694", 5: "Chapter XXI.", 6: 'id="s1"',
        190: "Sheete of Paper", 191: "Deede Poll not hereby otherwise charged",
        320: "VII.", 322: "before any of the matters", 324: "stamped and marked",
        327: "respective dutyes", 344: 'id="s9"', 369: "if any Deede",
        371: "not being a knowne Clerke", 372: "not marked or stamped",
        373: "for a lower duty", 375: "Five pounds", 376: "given in Evidence in any Court",
        377: "untill", 378: "Receipte produced", 381: "lawfull Marke or Stampe"}),
    "27280.md": (*CA, "code/gov/27280.md", {
        1: "§ 27280", 3: "affecting the title to or possession of real property may be recorded"}),
    "27320.md": (*CA, "code/gov/27320.md", {
        1: "§ 27320", 3: "year, month, day, hour, and minute of its reception",
        5: "Effective January 1, 2019"}),
    "27361.md": (*CA, "code/gov/27361.md", {
        1: "§ 27361", 3: "shall not exceed ten dollars ($10) for recording the first page and three dollars ($3) for each additional page",
        5: "extra", 7: "extra per page", 21: "entities exempted",
        23: "Effective July 16, 2021"}),
}


def check(data, online=False):
    check_files(data, online, TEXTS)
    for name, n, fragment in (
        ("46415.xml", "191", "Six pence"),
        ("27320.md", "3", "shall record it without delay"),
        ("27361.md", "3", "except the recorder may charge additional fees"),
    ):
        if fragment not in data[name]["lines"][n]:
            raise ValueError(f"Check the unit or qualifications in {name}")
    book = (ROOT / "monograph/monograph.tex").read_text()
    for phrase in ("A deed on paper lacking the required stamp could be refused as evidence",
                   "can charge a fee by the page", "Government Code, sections 27320 and 27361",
                   "clauses I, VII and IX", "given in Evidence in any Court"):
        if phrase not in book:
            raise ValueError("Revisit Claim 22 and its source notes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--online", action="store_true")
    check(json.loads((HERE / "deeds.json").read_text()), parser.parse_args().online)
    print("Checked the deed passages for L-22.")
