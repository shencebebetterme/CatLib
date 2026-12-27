/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:47:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkPowers
public import CatLib.CategoryTheory.Semisimple.AlgebraicFrame
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import CatLib.FusionCategory.FusionChannels.SimpleTensorator

/-! # Fullness on powers with at most one new simple at each step -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C] [Category.{0} D] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Linear k] {X Y : C} {X' Y' : D}
    {P : TensorLink F X X'} {Q : TensorLink F Y Y'}
set_option backward.isDefEq.respectTransparency false

/-- Outside the support of V there is at most one constituent of U,
and it occurs with multiplicity one. -/
def OneNew (k : Type) [Field k] [IsAlgClosed k] {C : Type*} [Category.{0} C]
    [FusionCategory k C] (U V : C) :=
  ∃ i : SimpleClass C, ∀ j : SimpleClass C, 0 < Module.finrank k (j.rep ⟶ U) →
    0 < Module.finrank k (j.rep ⟶ V) ∨ (j = i ∧ Module.finrank k (j.rep ⟶ U) = 1)

omit [CharZero k] in
private theorem scalar_remainder (h : OneNew k X Y) (f : X ⟶ X) :
    ∃ c : k, ∀ j : SimpleClass C, ∀ a : j.rep ⟶ X,
      0 < Module.finrank k (j.rep ⟶ Y) ∨ a ≫ (f - c • 𝟙 X) = 0 := by
  obtain ⟨i,h⟩ := h
  have scalar : ∃ c : k, Module.finrank k (i.rep ⟶ X) = 1 →
      ∀ a : i.rep ⟶ X, a ≫ f = c • a := by
    by_cases dim : Module.finrank k (i.rep ⟶ X) = 1
    · obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 <
        Module.finrank k (i.rep ⟶ X) by omega)
      have span := (finrank_eq_one_iff_of_nonzero' u hu).mp dim
      obtain ⟨c,hc⟩ := span (u ≫ f)
      refine ⟨c,fun _ a => ?_⟩
      obtain ⟨r,rfl⟩ := span a
      rw [Linear.smul_comp,← hc,smul_comm]
    exact ⟨0,fun e => (dim e).elim⟩
  obtain ⟨c,hc⟩ := scalar
  refine ⟨c,fun j a => ?_⟩
  by_cases z : a = 0
  · right; rw [z,Limits.zero_comp]
  rcases h j (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨a,z⟩) with p | ⟨rfl,d⟩
  · exact Or.inl p
  right
  rw [Preadditive.comp_sub,Linear.comp_smul,comp_id,hc d,sub_self]

/-- Endomorphisms of a step of the tower are generated additively by
scalars and morphisms factoring through the preceding step of the same parity. -/
theorem OneNew.induction (h : OneNew k X Y) (p : (X ⟶ X) → Prop)
    (zero : p 0) (add : ∀ f g, p f → p g → p (f + g))
    (scalar : ∀ c : k, p (c • 𝟙 X)) (factor : ∀ (u : X ⟶ Y) (v : Y ⟶ X), p (u ≫ v))
    (f : X ⟶ X) : p f := by
  obtain ⟨c,hc⟩ := scalar_remainder h f
  let g := f - c • 𝟙 X
  suffices t : p g by
    have l := add g _ t (scalar c)
    rwa [show g + c • 𝟙 X = f from sub_add_cancel _ _] at l
  obtain ⟨B⟩ := Semisimple.AlgebraicFrame.nonempty (k := k) (IsMultifusionCategory.semisimple (k := k) X)
  rw [← id_comp g,← B.total,Preadditive.sum_comp]
  have closed {ι : Type} (s : Finset ι) (a : ι → (X ⟶ X))
      (ha : ∀ i, p (a i)) : p (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact add _ _ (ha i) ih
  apply closed
  intro i
  rw [assoc]
  rcases hc (B.label i) (B.ι i) with pos | z
  · obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
    obtain ⟨v,r⟩ := (IsMultifusionCategory.semisimple (k := k) Y).simple_map_retract hu
    have l := factor (B.π i ≫ u) (v ≫ B.ι i ≫ g)
    rwa [assoc,← assoc u,r,id_comp] at l
  · change B.ι i ≫ g = 0 at z
    rw [z,Limits.comp_zero]
    exact zero

/-- Modulo maps factoring through Y the identity spans the endomorphism space. -/
theorem oneNew_full (h : OneNew k X Y) (a : P.FullPair Q) (b : Q.FullPair P) :
    P.FullPair P := by
  intro f
  exact h.induction (P.Lifts P) (P.lift_zero P) (fun _ _ x y => x.add y)
    (fun c => P.lift_id.smul c) (fun u v => (a u).comp (b v)) f

omit [CharZero k] [F.Additive] in
theorem simple_full (P : TensorLink F X X') [Simple X] : P.FullPair P := by
  intro f
  obtain ⟨c,h⟩ := (split_of_isAlgClosed C k X).surjective (End.of f)
  have eq : c • 𝟙 X = f := by simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom h
  rw [← eq]
  exact P.lift_id.smul c

theorem Dual.full [Simple X] [ExactPairing X X] [ExactPairing X' X'] (d : P.Dual)
    (h : ∀ n, OneNew k (tower X (n+2)) (tower X n)) (n : ℕ) :
    (P.power n).FullPair (P.power n) := by
  induction n with
  | zero =>
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    exact simple_full (unit F)
  | succ n ih =>
    cases n with
    | zero =>
      let : Simple (tower X 1) := Simple.of_iso (λ_ X)
      exact simple_full _
    | succ n =>
      exact oneNew_full (h n) ((d.slide (P.power (n+1)) (P.power n)).mpr ih)
        ((d.slide (P.power n) (P.power (n+1))).mp ih)

end CatLib.TensorLink
