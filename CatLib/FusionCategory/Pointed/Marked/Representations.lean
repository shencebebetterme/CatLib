/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:13:40 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Classification
public import CatLib.Models.FiniteGroupRepresentations.PointedDual
public import CatLib.FusionCategory.Grading.PrimeCentralRepresentation

/-! # The symmetric base FDRep(k,B) with its character marking -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding FiniteGroupRepresentations
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (k B : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommGroup B] [Fintype B]
local instance countNeZero : NeZero (Nat.card B : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩

abbrev representations : PointedBraidedFusion k where
  carrier := FDRep k B
  fusion := PointedFusionCategory.ofExisting k _ (pointed_of_commutative (K := k) (G := B))
  braiding := inferInstanceAs (BraidedCategory (FDRep k B))

def characterEquiv : (representations k B).U ≃* (B →* kˣ) := by
  have a : Nat.card (Skeleton (FDRep k B))ˣ = Nat.card B := by
    exact_mod_cast ((pointed_iff_card_units k).mp
      (pointed_of_commutative (K := k) (G := B))).trans (globalFPDim k B)
  let : Finite (Skeleton (FDRep k B))ˣ := Nat.finite_of_card_ne_zero
    (a.trans_ne Nat.card_pos.ne')
  exact MulEquiv.ofBijective (lineCharacter k B)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨line_injective k B,
      a.trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity B k).symm⟩)

theorem self_character (x : (representations k B).U) : scalar (representations k B) x = 1 := by
  let V : FDRep k B := rep x
  have dim : Module.finrank k V.V = 1 := line_dimension k B x
  have : Nontrivial V.V := Module.nontrivial_of_finrank_pos (R := k) (by rw [dim]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : V.V)
  have e : (β_ V V).hom = (scalar (representations k B) x : k) • 𝟙 (V ⊗ V) :=
    q_spec (representations k B) x (Iso.refl _)
  have h := congrArg (fun f : V ⊗ V ⟶ V ⊗ V => f.hom.hom.hom (v ⊗ₜ[k] v)) e.symm
  apply Units.ext
  apply smul_left_injective k (tmul_ne_zero_of_ne_zero k hv hv)
  exact h.trans (one_smul k _).symm

/-- The marking is fixed by the actual character of the one-dimensional representation. -/
def repBase : Base k B where
  P := representations k B
  label := (characterEquiv k B).symm
  trivial := self_character k B

theorem rep_exact :
    Function.Injective (repBase k B).toCohomology ∧
    (repBase k B).toCohomology.range = (ScalarH3.alternation B kˣ).ker ∧
    Function.Surjective (ScalarH3.alternation B kˣ) := (repBase k B).exact_sequence

end CatLib.PointedBraidedFusion
