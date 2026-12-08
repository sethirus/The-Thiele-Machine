# Reading the book beside someone who is learning it

Start where Devon started. He could build a rendering program. He had heard of a Turing machine and wanted to understand what one was. A reader can recognize a word, or know a great deal about something else, and still need to see an idea work for the first time.

For each printed sentence, read the sentence before it and the one that follows. Ask what the reader could actually point to, try or conclude by that point in the book. When the reader needs an earlier fact, bring back enough of the example to let them use it. Introduce a person when their question helps with the question on the table. Preserve their credit and explain which part of the answer is theirs.

Try each instruction literally. Identify who acts, where they are, which moves the example permits, and what they can see afterward. A finger can travel on a drawing. A point on its own supplies only one location. The reader needs to know when we change from the drawing to the thing drawn, from a state to its history, or from what somebody can know to what the machine keeps. Say where any extra information comes from.

Read the passage aloud in your head. Give a hard idea time to develop. Leave room for an observation, a surprise, a little humor at the narrator's expense, or an honest admission of difficulty. A question earns its place when the reader has some way to explore it. Avoid putting the reader through a string of questions whose answers only the author knows. Keep Devon’s accounts of his life grounded in what he has said.

Work the example. Check its starting conditions, units, available observations, and final answer. For a proof, locate the step that makes the conclusion follow. Keep definitions, choices, proved claims, borrowed results, and physical assumptions distinct in ordinary language. Preserve the strength and limits of the result when simplifying the prose.

Look at the actual page. Read every label, arrow, caption, table heading, footnote, and continuation. Check the direction, scale, and sequence against the prose. If a drawing makes an impossible action look possible, redraw it. Inspect the revised page afterward.

## What the voice sounds like on the page

Devon can know the name of a thing and still want somebody to show him how it works. Give the reader that same standing. At the first Turing machine, a coin marks the square being read, a pencil does the writing, and a scrap says which rule applies. Someone coming in halfway through can use those three things to take the next turn. That's a better test of the explanation than asking whether the reader remembers the word *head*.

Let a personal memory do its work once. When Devon and his dad watch *The Point!*, let Oblio and Arrow enter in the telling of the film. Introducing the boy, introducing the dog, and then starting the memory over makes the reader sit through the entrance twice. Preserve the real memory, the timing of the joke, and the part that leads back to the question on the paper.

At a hard sentence, finish these two thoughts in the margin: “Up to here the reader has seen …” and “This line lets them find out …”. For a new name, ask what the person was trying to explain. For a new symbol, say what someone could count or measure to give it a value. For an instruction, try handing the experiment to a friend halfway through. If the friend has to guess where the coin was or what was written on the scrap, supply the missing detail on the page.

## A decision for every line

Use the fixed 611-page edition at commit `0cff0a61f391d6200d3b2c6305b6426f1da09616`, PDF SHA-256 `ca229fe3782d3d782a387a07057cb1e48379a056c391cb70e16be5c067a3a805`. The cover is page 1. Each row in `line-audit.tsv` quotes one nonblank line from the layout-preserving PDF extraction. Its page and line identify it even when the words repeat. Preserve that original wording as edits move the typeset lines. `visual-audit.tsv` records what the eye sees, including words baked into artwork, marks, panels and deliberately blank leaves. Add a separate entry for each image-only label as it is found.

1. Read the line in sequence. Finish the sentence across the wrap, then come back to the words on this line. Resolve each pronoun. Ask what a reader can picture, using only what they have learned up to here. A heading can raise a question that its chapter answers. A claim in a proof needs its reasons by the time the reader uses it.
2. Try the action. Give the reader somewhere to stand, tell them what they can see, and work out what changes. A world with one location has nowhere for a fly to fall. An address on graph paper can pick out that location. An unanswered question attached to the location adds something new. Show the step where we add it.
3. Listen for Devon beside the reader. Let him show what puzzled him, how he tried it and where it led. Keep the reader’s competence intact. “I’d heard of a Turing machine. I just didn’t know what it was” makes room for exactly that reader. Dry humor earns space when seeing the joke also helps you see the thing. Names, analogies and changes of scale need a reason at the moment they enter.
4. Check the substance. Find what each number counts, which direction each implication goes, what assumptions pay for each conclusion, and which person or device has the evidence. If the figure supplies that evidence, follow the arrow or count the marks on the printed drawing. Watch for a caption that gives away information the person in the experiment could never see.
5. Enter **retain**, **revise** or **remove**, with a specific reason about these words. For a change, identify the replacement or its location in the source. **Pending** means no individual decision has been entered. A page summary cannot fill its lines. A retain decision may preserve a clause, a credit or a step in the reasoning inside a rewritten paragraph. If the problem is in the line’s own words, mark it for revision and say what changes. Treat each column separately when two columns land on one extraction line. Record any separately legible labels the extraction has run together.
6. Typeset each changed passage. Read its new words and its neighbors in the new PDF. Record that second reading separately from the decision about the original. Check that labels, pictures, and page turns still serve the revised passage. New material needs its own line decisions. Keep the original reading order even when a sentence moves. Read prose across page turns and read table cells down their columns as well as across their rows. A previous print check belongs to its recorded edition. When wording, a diagram or its neighbors change again, inspect the new setting before calling it final. Keep this working record outside the book.

A count reports only the rows that carry decisions. An extraction, a search, an earlier edition’s review or a successful build earns no reading credit.

Run `python docs/editorial/check_audit.py` from the checkout to match every line against the fixed edition and count recorded decisions. The check validates the inventory. The notes themselves are available to read and challenge.

In `revised-lines.tsv`, each entry quotes the new printed line and records what the second reading found. The edition key is the Git blob ID of that revision's `monograph/monograph.txt`. Recover a particular reading copy with `git cat-file -p BLOB_ID`. Revised-line entries have their own count and never increase coverage of the original edition.
