/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:44:11 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.Contraction

/-! # Iterating the projective summand estimate

After each tensor product keep only the complement of the projective
summands already found. The estimate is uniform in a left tensor factor,
so it can be iterated without any multiplicative dimension function.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveLifting
open CategoryTheory Category Limits MonoidalCategory Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D] (F : C ⥤ D) [F.Monoidal]
open scoped ZeroObject
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
set_option maxHeartbeats 800000

theorem step_iso {G R : C} {E T L N : D} (s : F.obj G ≅ E ⊞ T)
    (e : F.obj R ≅ L ⊞ N) :
    Nonempty (F.obj (G ⊗ R) ≅ ((E ⊗ F.obj R) ⊞ (T ⊗ L)) ⊞ (T ⊗ N)) :=
  ⟨(μIso F G R).symm ≪≫ (s ▷ᵢ F.obj R) ≪≫ (tensorRight _).mapBiprod E T ≪≫
    biprod.mapIso (Iso.refl _) ((T ◁ᵢ e) ≪≫ (tensorLeft T).mapBiprod L N) ≪≫
    (biprod.associator _ _ _).symm⟩

private theorem combine {m n a b c : ℕ} (p : (m+1)*a ≤ m*b)
    (q : (m+1)^n*b ≤ m^n*c) : (m+1)^(n+1)*a ≤ m^(n+1)*c := by
  rw [pow_succ,pow_succ,Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ p).trans ?_
  rw [Nat.mul_left_comm, Nat.mul_comm (m^n), Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ q

theorem iterate {G P : C} [Projective P] (h : Orthogonal F P)
    (r : Retract (𝟙_ C) G) {E T : D} [Projective E] (s : F.obj G ≅ E ⊞ T)
    (hs : IsSeparator E) (Y : D) (n : ℕ) :
    ∃ (R : C) (L N : D), Projective R ∧ Orthogonal F R ∧ Nonempty (Retract P R) ∧
      (∃ W : C, Nonempty (R ≅ W ⊗ P)) ∧ Projective L ∧ Nonempty (F.obj R ≅ L ⊞ N) ∧
      ∀ X : D, (Module.finrank k (E ⟶ T) + 1)^n * size k Y (X ⊗ N) ≤
        (Module.finrank k (E ⟶ T))^n * size k Y (X ⊗ F.obj R) := by
  induction n with
  | zero =>
    exact ⟨P,0,F.obj P,inferInstance,h,⟨Retract.refl _⟩,⟨_,⟨(λ_ P).symm⟩⟩,inferInstance,
      ⟨isoZeroBiprod (isZero_zero _)⟩,fun X => by simp⟩
  | succ n ih =>
    obtain ⟨R,L,N,hR,ho,⟨a⟩,⟨W,⟨j⟩⟩,hL,⟨e⟩,le⟩ := ih
    have := projective_tensor_right E (F.obj R)
    have := projective_tensor_left T L
    refine ⟨G ⊗ R,(E ⊗ F.obj R) ⊞ (T ⊗ L),T ⊗ N,projective_tensor_left _ _,
      tensor_orthogonal k F ho G,
      ⟨a.trans ((Retract.ofIso (λ_ R).symm).trans (r.map (tensorRight R)))⟩,
      ⟨G ⊗ W,⟨(G ◁ᵢ j) ≪≫ (α_ _ _ _).symm⟩⟩,inferInstance,step_iso k F s e,?_⟩
    intro X
    have t := le (X ⊗ F.obj G)
    rw [size_iso k Y (α_ X _ N),size_iso k Y ((α_ X _ (F.obj R)) ≪≫
      (X ◁ᵢ μIso F G R))] at t
    exact combine (contract_tensor k s hs Y X N) t

end CatLib.ProjectiveLifting
