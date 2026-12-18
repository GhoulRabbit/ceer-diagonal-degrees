# Verification for version 2.0

The article contains the proofs. The accompanying finite tests check several combinatorial steps. There is no formalization of the infinite constructions in this version.

## Lean checks

See the [scope and instructions](lean/README.md) and the [record](lean/checked.txt). Two builds with Lean 4.19.0 in fresh directories produced identical records. For the pruning lemma the verified conclusion is existence of a smaller-width witness for a single leaf predicate. For the extension lemma, extension of previously certified strings along legal initial columns is an explicit hypothesis.

## Build and page checks

Run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math available. The current PDF has 19 A4 pages.

### [Original build](https://github.com/GhoulRabbit/ceer-diagonal-degrees/tree/1f78010da57855952b8bf5ed1dfeaef4982103a9)

The release PDF was built with TeX Live 2024. The final log had no missing characters, overfull boxes, unresolved references or font substitutions. The PDF has 18 A4 pages. Its embedded fonts include the regular, bold and italic faces of Times New Roman and TeX Gyre Termes Math. The main text measures 12 points with a 19-point baseline and an extra 6 points between ordinary paragraphs.

## Finite tests

Run `python checks.py` with Python 3.10 or later and assertions enabled. The script uses the standard library. The recorded output was

```
protects 10431
pruning 65536
marked 761
reset 13320
```

- The protection test uses partitions of four through seven labels. It checks each allowed nonempty subset of an output part for a distinguished probe, preserving all higher protected classes.
- The pruning test covers all two-colorings of a four-by-four array. It also checks the two-column example before Lemma 3.2, where both leaves fail to preserve smallness at their exact lengths.
- The marked test explores histories of strict mergers of pairs of five labels while at least two classes remain. At each step it checks the section and projection of the marked copy, including all obsolete copies.
- The reset test checks individual permitted outputs after collapsing a prefix followed by a final copy of a nontrivial partition of five labels. The last reset ranges from zero through eight.

## Proof review

Separate AI review passes examined the effective compactness argument, the finite-injury construction, the further extension in Lemma 3.2, the support condition for bounds computed by earlier columns, and the two reductions with moving copies. The review led to an explicit explanation of how finite oracle observations can be extended to legal tuples. These reviews were part of manuscript preparation.

## Scope

The degree and model separations concern unrestricted diagonals. The distinction between computing some diagonal for each fixed instance and a uniform transformation on names is essential. The earlier paper on finite ranges supplies the strict finite-power hierarchy for the unmarked problem. The present article uses that result to deduce the marked hierarchy. No claim is made that the strict bounds uniquely determine the degree class.

## SHA-256 of the distributed files

```
326c61476303f46359a169fe48f54245716f3c69a2553ada3a9c8d7802dcf0f7  paper.pdf
7798f4bdb705252ced10508874f1754f782a8816d5f87d6faafca4a316de9d12  paper.tex
afa4a531e67030ac7d351babd3a73c327eba70244d4ce9bc6b3b1dcd14fca0cd  checks.py
```

