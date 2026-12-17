/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:42:16 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonComparison
public import CatLib.FusionCategory.Rigidity.FourthVanishing

/-! # A scalar primitive preserving normalization at the unit -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.DavydovYetter
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.FusionChannels CatLib.FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M}
local notation "L" => GradedVec.line k

private theorem zero_on_lines {P : Quad I M k} (h : Supported N P)
    (a b c : I) (hz : ∀ d e x y s t i j r l m n, P a b c d e x y s t i j r l m n = 0)
    (Z : GradedVec k I) : homFour N P (L a) (L b) (L c) Z = 0 := by
  apply Recoupling.fourfold_ext
  intro a' b' c' d e x y i j r w u v z
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases hc : c = c'
      · subst c'
        simp [homFour_pure h,hz]
      · let : Subsingleton (Fiber (L c) c') := GradedVec.line_off k hc
        simp [Subsingleton.elim v 0]
    · let : Subsingleton (Fiber (L b) b') := GradedVec.line_off k hb
      simp [Subsingleton.elim u 0]
  · let : Subsingleton (Fiber (L a) a') := GradedVec.line_off k ha
    simp [Subsingleton.elim w 0]

variable [IsAlgClosed k]

private theorem primitive_of_dimension_ne_zero
    (C : Type*) [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0)
    (p : PentagonFamily C) (hn : p.Natural) (hc : p.Closed) :
    ∃ b : AssociatorCochain C, d₃ C k b = p ∧
      ∀ W X Y, (∀ Z, p W X Y Z = 0) → b.atTriple W X Y = 0 := by
  let := FusionCategory.ofExisting k C
  exact p.exact_of_dimension_ne_zero k s hd hn hc

/-- Solving the fourth cocycle equation in the category supplies normalized
coefficients of the associator correction on every fusion channel. -/
theorem primitive (A : N.Recoupling k) [RigidCategory A.Space]
    (s : ∀ i : SimpleClass A.Space, i.rep ≅ (doubleDual A.Space).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0)
    {P : Quad I M k} (h : Supported N P) (hc : (family A P).Closed)
    (hz : ∀ a b c d e x y t u i j r l m n, a = N.unit ∨ b = N.unit →
      P a b c d e x y t u i j r l m n = 0) :
    ∃ B : Triple I M k, Admissible N B ∧
      (∀ a b c d p q, a = N.unit ∨ b = N.unit → B a b c d p q = 0) ∧ differential A.F B = P := by
  obtain ⟨b,hb,hz'⟩ :=
    primitive_of_dimension_ne_zero A.Space s hd (family A P) (natural A h) hc
  refine ⟨entries A b,admissible_entries A b,?_,?_⟩
  · intro a d c e p q hu
    have he : transformation A b (L a) (L d) (L c) = 0 :=
      hz' (L a) (L d) (L c)
        (zero_on_lines h a d c fun _ _ _ _ _ _ _ _ _ _ _ _ => hz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu)
    simp [entries,he]
  · rw [categorical_differential] at hb
    exact family_injective A
      (supported_differential (show Admissible N A.F from A.supportF) (admissible_entries A b)) h hb

end CatLib.FusionMultiplicity.PentagonCoordinates
