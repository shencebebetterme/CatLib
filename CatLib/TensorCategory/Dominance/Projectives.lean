/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:44:56 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.Iterate
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-! # Dominant tensor functors preserve projectives over any field

The estimate for iterated tensor products contradicts the uniform lower
bound on lifting defects along the tensor orbit of an indecomposable projective.
The proof uses no scalar endomorphism assumption and no simple unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveLifting
open CategoryTheory Category Limits MonoidalCategory Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
section
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D] (F : C ⥤ D) [F.Monoidal]

private theorem growth (m b : ℕ) : ∃ n : ℕ, b * m^n < (m+1)^n := by
  by_cases z : m = 0
  · exact ⟨1,by simp [z]⟩
  have le (n : ℕ) : (n+1)*m^n ≤ (m+1)^(n+1) := by
    induction n with
    | zero => simp
    | succ n h =>
      calc
        _ = (n+1)*m^n*m + m^(n+1) := by ring
        _ ≤ (m+1)^(n+1)*m + (m+1)^(n+1) :=
          Nat.add_le_add (Nat.mul_le_mul_right m h) (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by rw [← Nat.mul_succ,← pow_succ]
  refine ⟨b*m+1,lt_of_lt_of_le ?_ (le (b*m))⟩
  rw [pow_succ',← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.pos_of_ne_zero z) _)

private theorem incompatible {a b m n c : ℕ} (h : b * m^n < (m+1)^n) (p : 0 < a)
    (l : a ≤ b*c) (u : (m+1)^n*c ≤ m^n*a) : False := by
  apply h.not_ge
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    _ ≤ (m+1)^n*(b*c) := Nat.mul_le_mul_left _ l
    _ = b*((m+1)^n*c) := Nat.mul_left_comm _ _ _
    _ ≤ b*(m^n*a) := Nat.mul_le_mul_left _ u
    _ = _ := (Nat.mul_assoc ..).symm

/-- A uniform defect estimate along one tensor orbit is sufficient for
projectivity of the image. No finiteness assumption on the source. -/
theorem projective_of_bound (dom : IsDominant F) {P : C} [Projective P]
    (ind : Indecomposable P) (Y : D) (r : Retract (F.obj P) Y) (b : ℕ)
    (hb : ∀ R : C, Projective R → Orthogonal F R → (∃ W : C, Nonempty (R ≅ W ⊗ P)) →
      size k Y (F.obj R) ≤ b * defect k Y (F.obj R)) :
    Projective (F.obj P) := by
  by_contra bad
  obtain ⟨G,E,T,⟨u⟩,hp,hs,⟨s⟩⟩ := generator_summand k F dom
  obtain ⟨n,hn⟩ := growth (Module.finrank k (E ⟶ T)) b
  obtain ⟨R,L,N,pr,ho,⟨a⟩,w,pl,⟨e⟩,le⟩ :=
    iterate k F (cover_orthogonal k F ind bad) u s hs Y n
  have p := (positive k Y r bad).trans_le
    ((le_size k Y _).trans (size_epi k Y (a.map F).r))
  have lo := hb R pr ho w
  rw [defect_iso k Y e,defect_sum,projective,zero_add] at lo
  have hi := le (𝟙_ D)
  rw [size_iso k Y (λ_ N),size_iso k Y (λ_ (F.obj R))] at hi
  exact incompatible hn p (lo.trans (Nat.mul_le_mul_left b (le_size k Y N))) hi

end

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] (F : C ⥤ D) [F.Monoidal] [F.Additive]

theorem projective_cover (dom : IsDominant F) (P : SimpleProjectiveCovers C) (i : SimpleClass C) :
    Projective (F.obj (P.obj i)) := by
  have := P.projective i
  obtain ⟨Y,b,r,hb⟩ := bound k F P
  exact projective_of_bound k F dom ((P.isCover i).indecomposable k) Y (r i).some b
    (fun R hp ho _ => hb R hp ho)

include k in
/-- Dominance and additivity suffice for a strong monoidal functor between
finite multitensor categories to preserve projectives. -/
theorem preserves (dom : IsDominant F) : F.PreservesProjectiveObjects where
  projective_obj {Q} hQ := by
    let P := SimpleProjectiveCovers.choose k C
    obtain ⟨n,v,⟨e⟩⟩ := cover_summands k P Q
    let V := fun j => P.obj (v j)
    have : ∀ j, Projective ((F.obj ∘ V) j) := fun j => projective_cover k F dom P (v j)
    exact Projective.of_iso (F.mapIso e ≪≫ F.mapBiproduct V).symm (projective_biproduct (F.obj ∘ V))

end CatLib.ProjectiveLifting
