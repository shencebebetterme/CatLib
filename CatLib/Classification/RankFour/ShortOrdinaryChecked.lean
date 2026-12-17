/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:05:07 +08:00
-/
module

public import CatLib.Classification.RankFour.ShortOrdinaryWitness

/-! # Kernel certificates for the ordinary quadratic trace pairs -/

@[expose] public section
namespace CatLib.RankFour.ShortOrdinaryWitness
open CatLib.NumberTheory.ShortUnitTraces

private theorem checked_cons {l : List ℕ} {z n : ℕ} (first : checkedPair z n=true)
    (rest : l.all (checkedPair z)=true) : (n::l).all (checkedPair z)=true := by
  simp [first,rest]

/-- Check each pair separately so the kernel can release the preceding
finite calculation before reducing the next one. The final application
type-checks the list against the certified Pell descent. -/
scoped macro "check_ordinary_trace " z:num result:ident : command => do
  let zv := z.getNat
  let mut commands : Array Lean.Syntax := #[]
  let mut proof ← `(show ([] : List ℕ).all (checkedPair $z)=true from rfl)
  for n in (List.range 8002).reverse do
    let d := (n^2-4)*(zv^2-4)
    if 2 ≤ n && (Nat.sqrt d)^2=d then
      let name := Lean.mkIdent (Lean.Name.mkSimple s!"pair{zv}at{n}")
      let numeral := Lean.Syntax.mkNumLit (toString n)
      let cmd ← `(set_option maxHeartbeats 0 in
        set_option maxRecDepth 100000 in
        private theorem $name : checkedPair $z $numeral=true := by decide +kernel)
      commands := commands.push cmd
      proof ← `(checked_cons $name $proof)
  let finish ← `(private theorem $result : (candidates $z).all (checkedPair $z)=true := $proof)
  return ⟨Lean.mkNullNode (commands.push finish)⟩

check_ordinary_trace 3 trace3
check_ordinary_trace 4 trace4
check_ordinary_trace 5 trace5
check_ordinary_trace 6 trace6
check_ordinary_trace 7 trace7
check_ordinary_trace 8 trace8
check_ordinary_trace 9 trace9
check_ordinary_trace 10 trace10
check_ordinary_trace 11 trace11
check_ordinary_trace 12 trace12
check_ordinary_trace 13 trace13
check_ordinary_trace 14 trace14
check_ordinary_trace 15 trace15
check_ordinary_trace 16 trace16
check_ordinary_trace 17 trace17
check_ordinary_trace 18 trace18
check_ordinary_trace 19 trace19
check_ordinary_trace 20 trace20
check_ordinary_trace 21 trace21
check_ordinary_trace 22 trace22
check_ordinary_trace 23 trace23
check_ordinary_trace 24 trace24
check_ordinary_trace 25 trace25
check_ordinary_trace 26 trace26
check_ordinary_trace 27 trace27
check_ordinary_trace 28 trace28
check_ordinary_trace 29 trace29
check_ordinary_trace 30 trace30
check_ordinary_trace 31 trace31
check_ordinary_trace 32 trace32
check_ordinary_trace 33 trace33
check_ordinary_trace 34 trace34
check_ordinary_trace 35 trace35
check_ordinary_trace 36 trace36
check_ordinary_trace 37 trace37
check_ordinary_trace 38 trace38
check_ordinary_trace 39 trace39
check_ordinary_trace 40 trace40
check_ordinary_trace 41 trace41
check_ordinary_trace 42 trace42
check_ordinary_trace 43 trace43
check_ordinary_trace 44 trace44
check_ordinary_trace 45 trace45
check_ordinary_trace 46 trace46
check_ordinary_trace 47 trace47
check_ordinary_trace 48 trace48
check_ordinary_trace 49 trace49
check_ordinary_trace 50 trace50
check_ordinary_trace 51 trace51
check_ordinary_trace 52 trace52
check_ordinary_trace 53 trace53

/-- Every bounded pair in the unit-trace census passes the ordinary test. -/
theorem checked (z n : ℕ) (hz : z<54) (hn : n∈candidates z) : checkedPair z n=true := by
  apply List.all_eq_true.mp _ n hn
  interval_cases z
  · rfl
  · rfl
  · rfl
  · exact trace3
  · exact trace4
  · exact trace5
  · exact trace6
  · exact trace7
  · exact trace8
  · exact trace9
  · exact trace10
  · exact trace11
  · exact trace12
  · exact trace13
  · exact trace14
  · exact trace15
  · exact trace16
  · exact trace17
  · exact trace18
  · exact trace19
  · exact trace20
  · exact trace21
  · exact trace22
  · exact trace23
  · exact trace24
  · exact trace25
  · exact trace26
  · exact trace27
  · exact trace28
  · exact trace29
  · exact trace30
  · exact trace31
  · exact trace32
  · exact trace33
  · exact trace34
  · exact trace35
  · exact trace36
  · exact trace37
  · exact trace38
  · exact trace39
  · exact trace40
  · exact trace41
  · exact trace42
  · exact trace43
  · exact trace44
  · exact trace45
  · exact trace46
  · exact trace47
  · exact trace48
  · exact trace49
  · exact trace50
  · exact trace51
  · exact trace52
  · exact trace53
end CatLib.RankFour.ShortOrdinaryWitness
