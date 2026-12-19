/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:54:02 +08:00
-/
module

public import CatLib.Models.SlTwo.Tadpole
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Choosing the trivalent maps for a tadpole graph -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 1500000
variable {r : ℕ}
local notation "J" => Fin (r+1)
open Category Limits MonoidalPreadditive
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] {X : C} (G : Graph k r X)
set_option backward.isDefEq.respectTransparency false

abbrev Graph.obj (i : J) := (G.label i).rep

theorem step_symm (i j : J) : step i j = step j i := by
  unfold step
  rw [Nat.add_comm i.val j.val]

theorem step_one {i j : J} (h : step i j ≠ 0) : step i j = 1 := by
  unfold step at *
  split at * <;> simp_all

theorem Graph.span (i j : J) (u : G.obj j ⟶ G.obj i ⊗ X) (nu : u ≠ 0)
    (f : G.obj j ⟶ G.obj i ⊗ X) : ∃ a : k, a • u = f := by
  have d : Module.finrank k (G.obj j ⟶ G.obj i ⊗ X) = step i j := G.rule i j
  have p : 0 < step i j := d ▸ (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨u,nu⟩
  exact (finrank_eq_one_iff_of_nonzero' u nu).mp (d.trans (step_one p.ne')) f

private theorem edge (i j : J) :
    ∃ (u : G.obj j ⟶ G.obj i ⊗ X) (v : G.obj i ⊗ X ⟶ G.obj j),
      (step i j ≠ 0 → u ≫ v = 𝟙 _) ∧ (step i j = 0 → u = 0 ∧ v = 0) := by
  by_cases h : step i j = 0
  · exact ⟨0,0,fun n => (n h).elim,fun _ => ⟨rfl,rfl⟩⟩
  have d : Module.finrank k (G.obj j ⟶ G.obj i ⊗ X) = 1 := (G.rule i j).trans (step_one h)
  obtain ⟨u,nu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero (by rw [d]; decide))
  obtain ⟨v,r⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract nu
  exact ⟨u,v,fun _ => r,fun e => (h e).elim⟩

variable [ExactPairing X X]

/-- The scalar aᵢⱼ measures rotation of the projection along an edge to
the inclusion along the reverse edge. Forbidden edges use zero maps. -/
structure Edges where
  u : ∀ i j : J, G.obj j ⟶ G.obj i ⊗ X
  v : ∀ i j : J, G.obj i ⊗ X ⟶ G.obj j
  on : ∀ i j, step i j ≠ 0 → u i j ≫ v i j = 𝟙 _
  zero : ∀ i j, step i j = 0 → u i j = 0 ∧ v i j = 0
  a : J → J → kˣ
  rotate : ∀ i j, tensorRightHomEquiv _ X X _ (v i j) = (a i j : k) • u j i

theorem edges : Nonempty (Edges G) := by
  choose u v h using edge G
  have p (i j : J) : ∃ a : kˣ, tensorRightHomEquiv _ X X _ (v i j) = (a : k) • u j i := by
    let E := tensorRightHomLinearEquiv k (G.obj i) X X (G.obj j)
    change ∃ a : kˣ, E (v i j) = (a : k) • u j i
    by_cases z : step i j = 0
    · exact ⟨1,by rw [((h i j).2 z).2,((h j i).2 ((step_symm j i).trans z)).1,map_zero,smul_zero]⟩
    have un : u j i ≠ 0 := fun e => id_nonzero _ (by
      rw [← (h j i).1 (by rwa [step_symm]),e,zero_comp])
    have vn : v i j ≠ 0 := fun e => id_nonzero _ (by rw [← (h i j).1 z,e,comp_zero])
    obtain ⟨a,ha⟩ := G.span j i _ un (E (v i j))
    have na : a ≠ 0 := by
      rintro rfl
      exact vn (E.injective (by rw [← ha,zero_smul,map_zero]))
    exact ⟨Units.mk0 _ na,ha.symm⟩
  choose a ha using p
  exact ⟨⟨u,v,fun i j => (h i j).1,fun i j => (h i j).2,a,ha⟩⟩

def cup (A X : C) [ExactPairing X X] : A ⟶ (A ⊗ X) ⊗ X :=
  (ρ_ _).inv ≫ A ◁ η_ X X ≫ (α_ _ _ _).inv

def cap (A X : C) [ExactPairing X X] : (A ⊗ X) ⊗ X ⟶ A :=
  (α_ _ _ _).hom ≫ A ◁ ε_ X X ≫ (ρ_ _).hom

namespace Edges
variable {G} (B : Edges G)

theorem off (i j l : J) (n : j ≠ l) : B.u i j ≫ B.v i l = 0 := by
  by_contra z
  let := (isIso_iff_nonzero _).mpr z
  apply n
  apply G.label.injective
  simpa only [Graph.obj,SimpleClass.of_rep] using
    (SimpleClass.of_eq_iff.mpr ⟨asIso (B.u i j ≫ B.v i l)⟩)

theorem total (i : J) : ∑ j, B.v i j ≫ B.u i j = 𝟙 _ := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := k) (G.obj i ⊗ X))
  intro l f
  obtain ⟨j,rfl⟩ := G.label.surjective l
  change f ≫ _ = f ≫ 𝟙 _
  by_cases nf : f = 0
  · rw [nf,zero_comp,zero_comp]
  have d : Module.finrank k (G.obj j ⟶ G.obj i ⊗ X) = step i j := G.rule i j
  have nz : step i j ≠ 0 := by
    rw [← d]
    exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,nf⟩).ne'
  have un : B.u i j ≠ 0 := fun e => id_nonzero _ (by rw [← B.on i j nz,e,zero_comp])
  obtain ⟨a,rfl⟩ := G.span i j _ un f
  rw [Linear.smul_comp,Preadditive.comp_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
    ← assoc,B.on i j nz,id_comp,comp_id]
  intro l _ n
  rw [← assoc,B.off i j l n.symm,zero_comp]


theorem cup_proj (i j : J) :
    cup (G.obj i) X ≫ B.v i j ▷ X = (B.a i j : k) • B.u j i := by
  rw [cup,assoc,assoc]
  exact B.rotate i j

theorem inc_cap (i j : J) :
    B.u i j ▷ X ≫ cap (G.obj i) X = ((B.a j i : k)⁻¹) • B.v j i := by
  let E := tensorRightHomLinearEquiv k (G.obj j) X X (G.obj i)
  change E.symm (B.u i j) = _
  apply E.injective
  rw [LinearEquiv.apply_symm_apply,map_smul]
  change _ = _ • tensorRightHomEquiv _ X X _ _
  rw [B.rotate,inv_smul_smul₀ (Units.ne_zero _)]

end Edges

end CatLib.SlTwo.Tadpole
