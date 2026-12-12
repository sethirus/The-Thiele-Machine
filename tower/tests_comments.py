"""Checks on the comment stripper the tower keys proof files by."""
import os, sys, unittest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from book_checks import without_comments as w


class Comments(unittest.TestCase):
    def test_plain_and_nested(self):
        self.assertEqual(w("Lemma a (* note *) : True."), "Lemma a   : True.")
        self.assertEqual(w("x (* a (* b *) c *) y"), "x   y")
        self.assertEqual(w("a(**)b"), "a b")

    def test_comment_only_edits_give_the_same_text(self):
        self.assertEqual(w("Qed. (* not yet at a top place *)\n"), w("Qed. (* short of a top place *)\n"))
        self.assertNotEqual(w("Qed. (* c *)\n"), w("Qed.\n(* c *)\n"))        # moving code across a line is a change

    def test_strings(self):
        self.assertEqual(w('Definition s := "(* not a comment *)".'), 'Definition s := "(* not a comment *)".')
        self.assertEqual(w('a (* he said "*)" here *) b'), "a   b")           # the close mark inside the string does not close
        self.assertEqual(w('Definition q := "say ""hi"" (*".'), 'Definition q := "say ""hi"" (*".')

    def test_a_code_edit_is_seen(self):
        self.assertNotEqual(w("Lemma a : True. (* c *)"), w("Lemma a : False. (* c *)"))

    def test_left_open_is_never_mistaken_for_good(self):
        good = "Lemma a : True. (* c *)"
        self.assertNotEqual(w("Lemma a : True. (* c "), w(good))
        self.assertTrue(w("Lemma a : True. (* c ").startswith("\0LEFT OPEN\0"))
        self.assertTrue(w('Definition s := "open').startswith("\0LEFT OPEN\0"))

    def test_every_check_file_in_the_repo(self):
        folder = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "monograph", "checks")
        for name in sorted(os.listdir(folder)):
            if name.endswith(".v"):
                text = open(os.path.join(folder, name), encoding="utf-8").read()
                out = w(text)
                self.assertFalse(out.startswith("\0LEFT OPEN\0"), name)
                self.assertLess(len(out), len(text), name)                     # each one opens with a comment


if __name__ == "__main__":
    unittest.main()
