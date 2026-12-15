# A Cofinal Family for Regan's Intersection

Jiachen Ren, Southwest Petroleum University, China

## Reproducing the Lean checks

Run the commands below in the directory containing this file. They require
Git, Python 3, elan and network access to obtain Lean 4.12.0 and Mathlib.
The archive contains the paper sources in Lean and their replay driver.
No generated theorem objects or third-party libraries are distributed.

~~~sh
git clone --depth 1 --branch v4.12.0 https://github.com/leanprover-community/mathlib4.git work/m
cd work/m
lake exe cache get
cd ../..
python -B -X utf8 outputs/oracle-publication/verify_regan.py
~~~

Alternatively set LEAN to a Lean 4.12.0 executable and put a matching
Mathlib build and its dependencies on LEAN_PATH. Run just the Python
command. The script builds into a temporary directory, checks the printed
axiom dependencies and replays the local declarations in the Lean kernel.
Compare its final line with replay.txt. The platform banner may differ.

## Entry points

* outputs/ReganComplete.lean contains Cofinal.paper for the clocked model.
* outputs/TapeEquivalence.lean contains the universal interpreter and the
  polynomial simulations on tree words.
* outputs/TapeStandard.lean specifies all-path time bounds and existential
  acceptance on strings. outputs/TapePlain.lean gives both time bounds.
* outputs/TapeClasses.lean contains Cofinal.Tape.Port.multitape_equivalence
  for arbitrary string languages and oracles, including uniformity.
* outputs/carry-publication/formal/Replay.lean is the generic kernel driver.
  It does not import any mathematical result from another paper.

The appendix explains the two encodings and the distinction between the
formal stable-deadline price model and the per-call accounting argument.
The equivalence with finite collapse does not resolve the collapse question.
