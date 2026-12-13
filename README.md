# Taymiyyan logic research

**Question:** What can finite, source-attested particular cases justify about extensional analogy, and what remains underdetermined?

Part of [Hanbali formalization](https://github.com/larsbx/hanbali-formalization), reusing [Islamic Deontic Algebra](https://github.com/larsbx/usul-al-fiqh-deontic-circuits/tree/6df5be0b5d12bd36a0696a9052fc90b9b08e28e9/formal/lean).

## Implemented seed

`TaymiyyanLogic.lean` reuses `Usul.Cat.factorsOnB` (module `Usul.Cat.Factor`) and `Usul.Qiyas`. A source-aware adapter withholds a finite factor-consistency check unless the observations are nonempty, attested and structurally well-formed, and review coverage is certified.

For a finite list of observed pairs `(x, r)`, a feature map `e` is consistent when any two observed cases with equal features have equal rulings. The positive-result theorem is exactly this **observational** statement. It is not a theorem that the feature is the legally relevant ʿilla or that the classification generalizes.

The module reuses IDA's exact `dawaran_not_unique` theorem: different features can agree on observed cases and disagree on an unobserved particular. Existing `qiyas_determined`, `unattested_assignment` and `extensions_unique_iff_attested` set the next correspondence boundary.

Lean boundary theorems, axiom reports and synthetic examples accompany an independent Python finite oracle, including contradictory and unattested-feature controls.

## Source and research plan

Primary source targets (not yet ingested or certified here):

- Ibn Taymiyya, *al-Radd ʿalā al-Manṭiqiyyīn* (upstream work ID `ibn_taymiyya.radd_mantiqiyyin`, edition ID `openiti-radd-shamela7626`).
- Ibn Taymiyya's discussions of qiyās and universals in *Majmūʿ al-Fatāwā*; the IDA Qiyas module is an existing research starting point.
- Related arguments in *Darʾ Taʿāruḍ al-ʿAql wa-l-Naql*, subject to exact source verification.

This is a research programme, not a claim that Ibn Taymiyya's epistemology is identical to constructive type theory, finitism or a modern logic system.

### First proof obligations

- **TAY-01 — Argument extraction:** exact edition-pinned passages, explicit premises, conclusions, objections and semantic scope; separate the reconstruction from its historical attribution.
- **TAY-02 — Extensional interfaces:** source-reviewed particulars and feature maps; prove consistency, refutation and finite observational equivalence without assuming the truth of a feature on unobserved cases.
- **TAY-03 — Identification:** bind finite reachable-feature coverage to the upstream identification theorem; produce two model extensions whenever coverage fails under its hypotheses.
- **TAY-04 — Defeasible analogy:** provide independent counterexamples for omitted features and alternative partitions, and connect to upstream qiyās guard and objection semantics rather than inventing another legal inference engine.

## Build

```sh
lake build
python3 scripts/controls.py
```

Uses Lean 4.34.1 and an immutable shared-kernel dependency. Historical textual correspondence is open.
