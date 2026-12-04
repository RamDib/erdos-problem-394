# Erdős Problem 394

- [Proof (PDF)](paper/erdos394.pdf)
- [Lean project](lean/)
- Audit entry points: [StrongAudit.lean](lean/StrongAudit.lean) and [ShiftAudit.lean](lean/ShiftAudit.lean)

```sh
cd lean
lake build
lake env lean -DwarningAsError=true StrongAudit.lean
lake env lean -DwarningAsError=true ShiftAudit.lean
```
