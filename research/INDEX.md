# Research index

Generated from [registry.json](registry.json). Run `python3 scripts/research.py build`.

Status describes recorded evidence, not an automated judgment of scientific truth.

## Approaches

- [A001: Recover the four source statements and separate strategy domains](../research/approaches/A001.md) (completed)
  - Owner: Codex TLCA-8 / scope
  - Next: Check later editions and subsequent developments again at release.

- [A002: Beta syntax and tests for surviving redexes](../research/approaches/A002.md) (proposed)
  - Owner: Codex TLCA-8 / beta
  - Next: Use de Bruijn syntax, exact contractions and marked redexes. Test capture, erasure, duplication and nesting. Audit axioms and replay from source. Depends on #1 for scope only.

## Claims

No records yet.

## Experiments

No records yet.

## Questions

- [Q001: Cofinality: can finite commitments preserve access to all reducts?](../research/questions/Q001.md) (open)
  - Owner: Codex TLCA-8 / cofinal
  - Next: Assume full beta and a memoryless selector. Try projection along committed paths. Test loops with exits, nested residuals, duplication and erasure. Depends on #1.

- [Q002: Church-Rosser: connect finite orbit segments by fresh conversion paths](../research/questions/Q002.md) (open)
  - Owner: Codex TLCA-8 / conversion
  - Next: Assume conversion steps are permitted. Test whether all intermediate vertices can avoid a finite set, including normal endpoints. Compare the orbit condition to section 5 before claiming transfer. Depends on #1.

- [Q003: Enumeration: identify the initial state and prove or refute coverage](../research/questions/Q003.md) (open)
  - Owner: Codex TLCA-8 / enumeration
  - Next: Separate a fixed seed, one unary orbit from every term, and two-sided orbits. Test a class with infinitely many expansions and suffix collisions. Depends on #1.

- [Q004: Confluence function: separate totality from promised search](../research/questions/Q004.md) (open)
  - Owner: Codex TLCA-8 / confluence
  - Next: Test total output against two disjoint normal forms and nonnormalizing inputs. Check for additional arguments in section 3. Depends on #1.
