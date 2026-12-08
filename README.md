# Erdős Problem 394

- [Proof (PDF)](paper/erdos394.pdf) · [LaTeX source](paper/erdos394.tex)
- [Lean project](lean/)
- [Conditional bounds under `abc` (PDF)](paper/abc-extension.pdf) · [LaTeX source](paper/abc-extension.tex)

```sh
cd lean
lake build
lake env lean -DwarningAsError=true StrongAudit.lean
lake env lean -DwarningAsError=true ShiftAudit.lean
lake env lean -DwarningAsError=true Prop2TwistedCRT.lean
lake env lean -DwarningAsError=true Prop2WindowEndpoints.lean
lake env lean -DwarningAsError=true WeightedFullOrder.lean
lake env lean -DwarningAsError=true WeightedRealConcentration.lean
lake env lean -DwarningAsError=true ABCExtension.lean
```
