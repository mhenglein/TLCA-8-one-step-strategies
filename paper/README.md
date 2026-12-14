# Effective one-step strategies

| Paper | PDF | Main source | Appendices |
|---|---|---|---|
| One step at a time | [Four answers to TLCA 8](../output/pdf/one-step.pdf) | [one-step.tex](one-step.tex) | [Coding, proofs and limits](one-step-appendix.tex) |
| Can two contraction orbits always meet? | [Working paper on the stronger open question](../output/pdf/contractions.pdf) | [contractions.tex](contractions.tex) | [Finite choices, proper forks, guides and counters](contractions-appendix.tex) |

Both articles use the [same style](tlca8.sty) and [BibTeX database](references.bib). Edit the LaTeX sources. The articles include the technical appendices. Neither manuscript needs external figures or the Lean sources to compile. Both credit the TLCA 8 project and disclose AI assistance.

[Download all sources](https://raw.githubusercontent.com/mhenglein/TLCA-8-one-step-strategies/main/output/latex/TLCA-8-sources.zip). The archive includes the build script and license. Unpack into an empty directory. Start at the directory containing `paper/`.

## Rebuild or verify

With Tectonic 0.17.0 on the command path and Python 3.12 installed, run

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py
```

The last command builds both PDFs and the standalone source archive in `output/`. Tectonic may fetch standard TeX packages on first use. The build runs serially, with a fresh temporary directory and a three-minute limit per article. It checks the final TeX and BibTeX logs, PDF text, A4 format, internal destinations and link formats. In a full checkout it also checks local targets.

In a checkout with published outputs, use `.venv/bin/python paper/build.py --check` to compare the PDFs and archive byte for byte without updating them. The release uses UTC and a fixed build date. Different TeX bundles or engines may produce different bytes.

To compile only the PDFs with Tectonic, run

```sh
mkdir -p output/pdf
(cd paper && SOURCE_DATE_EPOCH=1797120000 TZ=UTC tectonic --untrusted -o ../output/pdf one-step.tex)
(cd paper && SOURCE_DATE_EPOCH=1797120000 TZ=UTC tectonic --untrusted -o ../output/pdf contractions.tex)
```

## Proofs and evidence

* The first paper covers [cofinality](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/research/claims/C002.md), [joining](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/research/claims/C003.md), [enumeration](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/research/claims/C004.md) and [the impossibility of a total selector](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/research/claims/C005.md). Its declaration links use [70ce1e4](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/70ce1e48a663bd2157737add945fba1f14c28f79/formal).
* The [stronger question](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/research/questions/Q005.md) requires contraction on every reducible input. Sections 6–8 give the nonrepeating, periodic and bounded cycle results. Sections 9–11 give four size counterexamples, reduce comparison to closed fixed points and rule out two tests based on surviving labels and on separate comparison of the two parts of an application. New [component declarations](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/af40adbf1fa66ad49554b279791119e655360b1f/formal/FrontierResearch/RootPair.lean#L66) use af40adb. Section 12 proves a [sufficient condition](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/238458f57600c6bfef63e4e176433f48b7f73b06/formal/FrontierResearch/EndProgram.lean#L44) using paths around finite sets. It verifies the hypothesis in the infinite identity-chain class. Section 13 [reduces the hypothesis](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/b6be87c0756e9762f68869ef372e3b5640b39e4e/formal/FrontierResearch/EndSealRoot.lean#L27) to classes containing a closed periodic root redex. The hypothesis is still open. Earlier links use [ea3adaf](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/ea3adafbb0fe6af597c5328b54959c4c38dcce70/formal).
* Sections 14–17 study weak head paths and distance between orbits. Section 18 [restricts the test to two weak head steps](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/d883e4074c94df49c2772b995593ef1100113755/formal/FrontierResearch/PassCriterion.lean#L34). Section 19 [gives a class](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/bac2426b255f9ef54890f4a146fb9aee7c91aec3/formal/FrontierResearch/DelayLimit.lean#L32) that satisfies avoidance even though the distance test fails.
* Section 20 [reduces the test to classes with a finite trap](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/91c4a55ae1e5bc5d962789a74d4012f6d07bf559/formal/FrontierResearch/TrapCriterion.lean#L73). A [singleton trap](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/91c4a55ae1e5bc5d962789a74d4012f6d07bf559/formal/FrontierResearch/TrapExample.lean#L52) can coexist with avoidance. The two restrictions in Sections 18 and 20 apply separately.
* Section 21 [reduces finite avoidance to pairs](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/97ac31cbde8df88f75271e859045b1d6d2055952/formal/FrontierResearch/OriginsPair.lean#L68) of terms with infinitely many periodic returns. Section 22 gives [arbitrarily long forced suffixes](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/97ac31cbde8df88f75271e859045b1d6d2055952/formal/FrontierResearch/ForcedExample.lean#L16) as the class varies. The general pair test remains open.
* Section 23 gives a [conditional construction](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/6ebcf9574333c5eb6f83637a395fdef29da98ab3/formal/FrontierResearch/AnchorProgram.lean#L60) using a computably enumerable set of periodic representatives. It must contain at most one per conversion class and cover every failure of finite avoidance with infinitely many periodic terms, apart from [finitely many classes](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/6ebcf9574333c5eb6f83637a395fdef29da98ab3/formal/FrontierResearch/AnchorFinite.lean#L34). Existence of such a set remains open.
* Sections 24–25 reduce the selection premise first to [periodic root redexes](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/812a1fd89dfe87638c0f83dd1a11597817cbdab7/formal/FrontierResearch/NamesEquivalence.lean#L51) and then to [closed periodic root redexes](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/6221550df773e4406a9a9589471caf385fd17720/formal/FrontierResearch/TransientProgram.lean#L75). An exact finite test chooses the same substitution throughout a periodic class. Both conditions suffice for the strategy. Neither is proved unconditionally.
* Section 26 proves that [one side suffices](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/a2a2866c0e5dd12a3e0aae97058d90e1d1747933/formal/FrontierResearch/SidesChoice.lean#L72) to reach an active application from terms whose two components match up to conversion. The choice can matter. If two matching origins fail the test, [one component class has infinitely many recurrent terms and the other only finitely many](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/08a3fa1e5137088131037b4dbf3f275b931361d4/formal/FrontierResearch/ComponentObstruction.lean#L43). The general pair test remains open.
* Section 26.2 shows that both infinite families must [contain arbitrarily large balls for parallel reduction](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/db462db3a6713b2c8fa657f703830ed19942e24a/formal/FrontierResearch/BallsLarge.lean#L54). [Two erasing terms](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/db462db3a6713b2c8fa657f703830ed19942e24a/formal/FrontierResearch/BallsBoundary.lean#L132) show why infinitude alone is insufficient.
* Section 27 [characterises global finite avoidance](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/9b471a257b275ac5b49f2c68967292125686f38f/formal/FrontierResearch/SourcesCriterion.lean#L70) by intersections of infinite sets of periodic predecessors. The targets can be any convertible terms. It also gives [one source for every eligible target in a class](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/9b471a257b275ac5b49f2c68967292125686f38f/formal/FrontierResearch/SourcesTogether.lean#L37). The intersection condition remains open.
* Run `./formal/check.sh` in the full repository with Lean 4.33.1 and Python 3. See the [formal check](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/formal/README.md), [source guide](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/sources/README.md), [initial review](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/reviews/exposition.md) and [journal edition review](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/main/reviews/journal.md).
