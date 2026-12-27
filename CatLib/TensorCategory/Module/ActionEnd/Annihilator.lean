/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:32:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.NaturalAction

/-! # Matching annihilators of simple objects -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.NaturalAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [FiniteAbelianCategory k M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    [FiniteAbelianCategory k N]
    {R : Mon C} (a : NaturalAction R M) (b : NaturalAction R N)

/-- Vanishing at every object detects zero operations. -/
def DetectsZero : Prop :=
  ∀ {T : C} (f : T ⟶ R.X), (∀ m : M, a.eval f m = 0) → f = 0

/-- Containment of the annihilators in terms of generalized elements. -/
def Below (m : M) (n : N) : Prop :=
  ∀ (T : C) (f : T ⟶ R.X), a.eval f m = 0 → b.eval f n = 0

omit [FiniteAbelianCategory k M] in
theorem eval_zero_of_separator {G : M} (sep : IsSeparator G)
    {T : C} (f : T ⟶ R.X) (h : a.eval f G = 0) (m : M) : a.eval f m = 0 := by
  let F := actionLeft M T
  let : PreservesFiniteColimits F := (actionLeft_exact T).2
  let p := biproduct.desc (Module.finBasis k (G ⟶ m))
  have : Epi p := FiniteRightAdjoint.epi_basisDesc k G m sep
  apply (cancel_epi (F.map p)).mp
  apply FiniteRightAdjoint.mapBiproduct_ext F (fun _ : Fin (Module.finrank k (G ⟶ m)) => G)
  intro i
  rw [← F.map_comp_assoc,comp_zero,comp_zero]
  exact (a.natural f _).trans (by rw [h,zero_comp])

omit [Linear k M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M] in
theorem kill_extension {T U : C} (f : T ⟶ R.X) (g : U ⟶ R.X)
    (S : ShortComplex M) (hs : S.ShortExact)
    (l : a.eval f S.X₁ = 0) (r : a.eval g S.X₃ = 0) :
    a.eval ((f ⊗ₘ g) ≫ μ[R.X]) S.X₂ = 0 := by
  have z : a.eval g S.X₂ ≫ S.g = 0 := by rw [← a.natural,r,comp_zero]
  let := hs.mono_f
  rw [a.eval_mul,← hs.exact.lift_f _ z,actionHomRight_comp,assoc,a.natural,l,
    zero_comp,comp_zero,comp_zero]

omit [FiniteAbelianCategory k N] in
/-- If a natural action detects zero, the annihilator of any simple
object in another representation contains one arising from a simple
object in this category. Use the composition series of a separator. -/
theorem exists_below (faith : a.DetectsZero) (n : N) [Simple n] :
    ∃ m : M, Simple m ∧ a.Below b m n := by
  by_contra! h
  obtain ⟨G,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  have step (m : M) : ∃ (T : C) (f : T ⟶ R.X), a.eval f m = 0 ∧ Epi (b.eval f n) := by
    obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) m
    induction s with
    | zero z =>
      refine ⟨_,η[R.X],z.eq_of_tgt _ _,?_⟩
      rw [eval,b.one]
      infer_instance
    | snoc S hs simple prev ih =>
      obtain ⟨T,f,l,e⟩ := ih
      have t := h S.X₃ simple
      unfold Below at t
      push Not at t
      obtain ⟨U,g,r,w⟩ := t
      let := epi_of_nonzero_to_simple w
      let : PreservesFiniteColimits (actionLeft N T) := (actionLeft_exact T).2
      refine ⟨_,_,a.kill_extension f g S hs l r,?_⟩
      rw [b.eval_mul]
      change Epi ((αₗ T U n).hom ≫ (actionLeft N T).map (b.eval g n) ≫ b.eval f n)
      infer_instance
  obtain ⟨T,f,z,e⟩ := step G
  have eq := faith f (a.eval_zero_of_separator sep f z)
  apply id_nonzero n
  apply (cancel_epi (b.eval f n)).mp
  rw [comp_id,comp_zero,eq,eval]
  let : (actionRight C n).Additive := Functor.additive_of_preserves_binary_products _
  exact (congrArg (· ≫ b.act.app n) ((actionRight C n).map_zero T R.X)).trans zero_comp

end CatLib.ActionEnd.NaturalAction
