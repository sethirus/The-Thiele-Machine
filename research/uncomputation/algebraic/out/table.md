| h | bits B | pebbling, fastest: ops (erasures) | pebbling, fewest erasures: erasures (ops) | reversible pebbling ops | BOC ops, 0 erasures | Cook-Mertz ops, 0 erasures |
|---|---|---|---|---|---|---|
| 2 | 3 | impossible | impossible | impossible | 36 | does not fit |
| 2 | 4 | 13 (2) | 1 (15) | impossible | 36 | does not fit |
| 2 | 5 | 13 (1) | 0 (17) | 17 | 36 | does not fit |
| 3 | 3 | impossible | impossible | impossible | 148 | does not fit |
| 3 | 4 | impossible | impossible | impossible | 148 | does not fit |
| 3 | 5 | 29 (4) | 1 (41) | impossible | 148 | does not fit |
| 3 | 6 | 29 (4) | 0 (53) | 53 | 148 | 345 |
| 4 | 3 | impossible | impossible | impossible | 596 | does not fit |
| 4 | 5 | impossible | impossible | impossible | 596 | does not fit |
| 4 | 6 | 61 (10) | 1 (115) | impossible | 596 | 2073 |
| 4 | 7 | 61 (7) | 0 (155) | 155 | 596 | 2073 |
| 5 | 3 | impossible | impossible | impossible | 2388 | does not fit |
| 5 | 6 | impossible | impossible | impossible | 2388 | 12441 |
| 5 | 7 | 125 (18) | 3 (271) | impossible | 2388 | 12441 |
| 5 | 8 | 125 (14) | 0 (429) | 429 | 2388 | 12441 |

control (program counter) bits, ceil(log2(ops+1)):
2 BOC 6 CM 6
3 BOC 8 CM 9
4 BOC 10 CM 12
5 BOC 12 CM 14

erasure/time frontier of clean pebbling at each slot count:
2 4 1:15 2:13
2 5 0:17 1:13
3 5 1:41 2:37 3:33 4:29
3 6 0:53 1:37 2:33 3:31 4:29
3 7 0:45 1:33 2:29
4 6 1:115 2:99 3:83 4:79 5:75 6:71 7:67 8:65 9:63 10:61
4 7 0:155 1:97 2:85 3:75 4:71 5:67 6:63 7:61
4 8 0:115 1:93 2:81 3:69 4:65 5:63 6:61
5 7 3:271 4:213 5:197 6:181 7:169 8:159 9:153 10:149 11:145 12:141 13:137 14:133 15:131 16:129 17:127 18:125
5 8 0:429 1:265 2:219 3:197 4:185 5:173 6:161 7:149 8:143 9:139 10:135 11:131 12:129 13:127 14:125
