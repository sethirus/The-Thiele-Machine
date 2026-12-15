# What has to survive the handoff between two frames?

Put a green card in front of the camera. Tuck a red slip behind its left edge and a yellow slip a little farther behind its right edge. Take either slip away while the camera is at home. Look at the picture. Can you tell which one I took?

![Actual rendered frames. At home the green card hides both slips. One step left exposes red and two steps right expose yellow. A second row shows near and far cards matching at home and separating after a step.](handoff.png)

Suppose I hand you the picture and leave the room. If all you have to do is put it back on the screen, you have everything you need. Now I give you the camera buttons too. One step to the left uncovers twelve red pixels if the red slip is there. One step to the right still hides the yellow slip. A *second* step to the right uncovers twelve yellow pixels if it is there. Even saving the depth of every visible pixel at home would leave you stuck. Every ray that hits a slip at home hits the same green card first.

## How much has to survive?

We tried sixteen scenes. The green card stays put. Four other cards can each be present or absent. Two are the slips just described. A third stays behind the green card all along the rail. A fourth is outside every shot. The next stage already knows the card templates, where home is and how the camera works. What must it learn about *which scene it got* at handoff?

| Buttons available from home | Scenes it can tell apart, counting groups | Smallest fixed number of bits to hand over |
| --- | ---: | ---: |
| Show the home frame again | 1 | 0 |
| Move left, repeatedly if desired | 2 | 1 |
| Move right, repeatedly if desired | 2 | 1 |
| Move left, right or stay, in any order | 4 | 2 |

Here is the proof behind that last row. There are four possible answers to “which slips are there?” A trip left reads one answer and a trip right reads the other. If two different pairs were handed over with the same message, the next stage would have to show two different pictures after exactly the same presses. One bit gives you only two messages. Two bits suffice: send one for each slip and draw the scene they specify. The other two cards never change a pixel on this rail. This counts the information about this start, with the scene templates shared in advance. The templates and renderer still take storage.

We also tested a different handoff that sends ordinary geometry records. In the scene containing all five cards, the checker tried every one of the 32 subsets. Exactly one smallest subset reproduced every frame: the green card and the two slips. That cuts the card payload from 65 bytes to 39 in the same format (five signed 16-bit coordinates and three color bytes per card). The camera, card format and drawing code are shared. This is a minimum among subsets of these cards.

The bottom row of the picture gives a second reason to keep scene information. Move an isolated card twice as far away and double its width and height. At home every pixel matches. Move the camera one step sideways and 64 pixels differ. Depth distinguishes *these* two starts. The slips show why saving frontmost depth alone would still lose information in the first experiment.

## What if the next stage has to replay the camera buttons?

Keep one known scene loaded. After a press, give the next stage the camera position and the tick number. The three buttons are left, stay and right. Press left at the left stop and the camera stays put. That gives the same picture as pressing stay. How much extra memory does a recorder need to tell the two presses apart later?

| What one tick may do with arrivals at the same position | Minimum number of extra settings at tick ten, enough for any position | Can a fixed amount last forever? |
| --- | ---: | --- |
| Keep every arrival distinct so all ten presses can be recovered | 11,859 | No |
| Allow up to two arrivals to share one finish per tick | 41 | No |
| Allow up to three arrivals to share one finish per tick | 1 | Yes |

An arrival is the old recorder setting, the old camera position and the button taken. The middle row limits the loss *at each press*. It makes no promise that a whole ten-press history can be recovered. One setting in the last row means zero extra bits. If tomorrow's only job is to draw the next frame, leaving out the recorder is exactly right.

You can check the count on this rail with pencil and paper. Write five numbers from left to right. Start at home with `0 0 1 0 0`. Each press sends each count along its three button arrows. At the left end, two arrows stay there and one goes right. At an interior position, one goes each way and one stays put. At the right end, two stay and one goes left. Sum arrivals at each position, divide by the permitted number sharing a finish, and round up. These are the exact counts by the drawer proof in Chapter 16.9. With limit one the tenth row sums to 59,049, one for each string of ten presses. The largest entry is 11,859 because the current position is already visible. With limit two the sum grows by at least half of its previous value at every tick. Even five positions cannot absorb that growth forever. With limit three every position has at most three incoming arrows, so one setting per position always works.

The checker takes destinations numbered from 0 on the left to 4 on the right, with home at 2. From the repository root run

```sh
for limit in 1 2 3; do
    python monograph/checks/ch16_reusable_drawer.py --start 2 --ticks 10 --limit "$limit" \
        --board '[[0,0,1],[0,1,2],[1,2,3],[2,3,4],[3,4,4]]'
done
```

## Reproduce it

From the repository root run `python research/renderer/handoff.py`. To regenerate the picture, add `--figure research/renderer/handoff.png` (requires Pillow with support for `ImageFont.load_default(size=...)`). The checks themselves use the Python standard library.

This is a reference renderer for Claim 117j. It draws static, opaque rectangles with fixed colors, without shadows, on a 48 by 32 pixel screen. The camera moves one unit per press and stops at either end of a five-position rail. The only observation is the RGB picture. The checker starts at home, follows every available button until it finds no new position, and compares the full frame at each position. That covers arbitrarily long button sequences: the camera position after each press depends only on its previous position and that button. There is no clock, animation or other changing state.

This procedure gives a renderer developer two concrete outputs: geometry that can be dropped for the promised views, and the shortest camera move that exposes an unsafe deletion. A free-flying camera, moving lights, shadows or transparency change what has to be tested. The original digital DNA implementation has not been tested here.

## Check both handoffs

Run `python research/renderer/check_rail.py` with Coq installed. The
[printed proof](../../monograph/camera_rail.tex) gives the projected
edges directly. The checker draws from those edges independently and compares
each pixel with the ray renderer for all 32 subsets and the isolated far card,
at all five positions. It tests the decoder with each set of buttons and packs
the individual button arrivals into numbered settings for ten ticks.

[Rail.v](Rail.v) checks the column spans, the two depth trials, recovery of
both visible flags and the one-bit impossibility. Its recorder proof gives
the least width at every tick, the three tenth rows and the bounded versus
unbounded cases. The replay checks the assumptions of all thirteen results
and rechecks the compiled module in the Coq kernel.
