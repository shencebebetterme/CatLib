/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:39:04 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Entries

/-! # Coordinates and changes of basis for multiplicity-free edges -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category Limits
variable {k I : Type*} [Field k] [Fintype I] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {V : I → C} {X G : C ⥤ C} {R S : I → I → Prop}
    (b : Basis k V) (h : Vertical V X R) (g : Vertical V G S)

namespace Vertical

/-- An arrow into a translation is determined by its one projection. -/
theorem include_edge (x z : I) (f : V z ⟶ X.obj (V x)) :
    f = (b.scale z).symm (f ≫ h.out x z) • h.into x z := by
  conv_lhs => rw [← comp_id f,← h.resolve,Preadditive.comp_sum]
  rw [Finset.sum_eq_single z]
  · conv_lhs => rw [← assoc,← b.recover z (f ≫ h.out x z),Linear.smul_comp,id_comp]
  · intro j _ ne
    rw [← assoc,b.orthogonal ne.symm (f ≫ h.out x j),zero_comp]
  simp

variable (w : I → I → k) (nz : ∀ x y, w x y ≠ 0)

/-- Change edge bases by rescaling the projections. -/
def rescale : Vertical V X R where
  into x y := (w x y)⁻¹ • h.into x y
  out x y := w x y • h.out x y
  dual x y e := by rw [Linear.smul_comp,Linear.comp_smul,smul_smul,inv_mul_cancel₀ (nz x y),
    one_smul,h.dual x y e]
  zero x y e := by simp [(h.zero x y e).1,(h.zero x y e).2]
  resolve x := by
    simp only [Linear.smul_comp,Linear.comp_smul,smul_smul,inv_mul_cancel₀ (nz _ _),one_smul,h.resolve]

end Vertical

variable (χ : G ⋙ X ≅ X ⋙ G)

/-- A square of multiplicity-free edges. The first intermediate vertex
is the horizontal neighbor, in the same order as `Crossing.D`. -/
def cell (x j v z : I) : k :=
  (b.scale z).symm (h.into v z ≫ X.map (g.into x v) ≫ χ.hom.app (V x) ≫
    G.map (h.out x j) ≫ g.out j z)

theorem cell_zero [G.Additive] [X.Additive] (x j v z : I)
    (u : ¬ (R x j ∧ S x v ∧ R v z ∧ S j z)) : cell b h g χ x j v z = 0 := by
  unfold cell
  by_cases p : R x j
  · by_cases q : S x v
    · by_cases t : R v z
      · simp [(g.zero j z (fun e => u ⟨p,q,t,e⟩)).2]
      simp [(h.zero v z t).1]
    simp [(g.zero x v q).1]
  simp [(h.zero x j p).2]

theorem cell_into (x j v z : I) :
    h.into v z ≫ X.map (g.into x v) ≫ χ.hom.app (V x) ≫ G.map (h.out x j) =
      cell b h g χ x j v z • g.into j z := by
  simpa only [assoc,cell] using g.include_edge b j z
    (h.into v z ≫ X.map (g.into x v) ≫ χ.hom.app (V x) ≫ G.map (h.out x j))

/-- Opposite crossings on the two-step paths compose to the identity. -/
theorem cell_orthogonal [X.Additive] [G.Additive] [DecidableEq I]
    (x j l z : I) (e : R x j) (f : S j z) :
    ∑ v, cell b h g χ x j v z * cell b g h χ.symm x v l z = if j = l then 1 else 0 := by
  apply (b.scale z).injective
  rw [map_sum]
  let p := g.into l z ≫ G.map (h.into x l) ≫ χ.inv.app (V x)
  let q : X.obj (G.obj (V x)) ⟶ V z := χ.hom.app (V x) ≫ G.map (h.out x j) ≫ g.out j z
  trans p ≫ q
  · conv_rhs => rw [← id_comp q,← X.map_id,← g.resolve,X.map_sum,Preadditive.sum_comp,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have a : p ≫ X.map (g.out x v) = cell b g h χ.symm x v l z • h.into v z := by
      simpa only [p,assoc,Iso.symm_hom] using cell_into b g h χ.symm x v l z
    rw [X.map_comp,assoc (X.map (g.out x v)),← assoc p,a,Linear.smul_comp]
    dsimp only [q]
    have u := cell_into b h g χ x j v z
    have t : h.into v z ≫ X.map (g.into x v) ≫ χ.hom.app (V x) ≫ G.map (h.out x j) ≫
        g.out j z = (cell b h g χ x j v z • g.into j z) ≫ g.out j z := by
      simpa only [assoc] using congrArg (· ≫ g.out j z) u
    rw [t,Linear.smul_comp,g.dual j z f,
      smul_smul,mul_comm,b.scale_apply]
  · dsimp only [p,q]
    simp only [assoc,Iso.inv_hom_id_app_assoc,← G.map_comp_assoc]
    by_cases a : j = l
    · subst l
      rw [h.dual x j e,G.map_id,id_comp,g.dual j z f]
      simp [b.scale_apply]
    · rw [b.orthogonal (Ne.symm a) (h.into x l ≫ h.out x j)]
      simp [a]

variable (w : I → I → k) (nz : ∀ x y, w x y ≠ 0)

theorem cell_rescale [X.Linear k] [G.Linear k]
    (t : I → I → k) (nt : ∀ x y, t x y ≠ 0) (x j v z : I) :
    cell b (h.rescale w nz) (g.rescale t nt) χ x j v z =
      (w x j * t j z / (t x v * w v z)) * cell b h g χ x j v z := by
  simp only [cell,Vertical.rescale,Functor.map_smul,Linear.smul_comp,Linear.comp_smul,map_smul,
    smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring


end CatLib.Connection
