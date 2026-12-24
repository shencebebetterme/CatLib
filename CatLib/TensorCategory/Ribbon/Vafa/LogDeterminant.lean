/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:29:13 +08:00
-/
module

public import CatLib.GroupTheory.RationalLogarithm
public import CatLib.CategoryTheory.Abelian.CentralSubquotients
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.Linarith

/-! # Rational bounds for determinants of central operators -/

@[expose] public section
noncomputable section
namespace CatLib.Vafa
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] (χ : Additive kˣ →+ ℚ)

open scoped Classical in
def log (a : k) : ℚ := if h : a ≠ 0 then χ (Additive.ofMul (Units.mk0 a h)) else 0

theorem log_mul {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    log χ (a*b) = log χ a + log χ b := by
  simp only [log,dite_eq_left (mul_ne_zero ha hb),dite_eq_left ha,dite_eq_left hb,← map_add]
  apply congrArg χ
  apply Additive.toMul.injective
  exact Units.ext rfl

theorem log_pow {a : k} (ha : a ≠ 0) (n : ℕ) :
    log χ (a^n) = n * log χ a := by
  induction n with
  | zero =>
    have := log_mul χ (one_ne_zero (α := k)) one_ne_zero
    rw [one_mul] at this
    rw [pow_zero,Nat.cast_zero,zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ,log_mul χ (pow_ne_zero n ha) ha,ih,Nat.cast_succ,add_mul,one_mul]

theorem log_prod (s : Multiset k) (M : ℚ) (h : ∀ x ∈ s, x ≠ 0 ∧ |log χ x| ≤ M) :
    s.prod ≠ 0 ∧ |log χ s.prod| ≤ s.card * M := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero,Multiset.card_zero,Nat.cast_zero,zero_mul]
    exact ⟨one_ne_zero,by simpa using le_of_eq (congrArg abs (log_pow χ (one_ne_zero (α := k)) 0))⟩
  | cons x s ih =>
    obtain ⟨hx,b⟩ := h x (by simp)
    obtain ⟨hs,a⟩ := ih fun y hy => h y (by simp [hy])
    rw [Multiset.prod_cons,log_mul χ hx hs,Multiset.card_cons,Nat.cast_succ,add_mul,one_mul]
    exact ⟨mul_ne_zero hx hs,(abs_add_le _ _).trans (by linarith)⟩

variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]
  (F : C ⥤ C) [F.Additive] [F.Linear k] (W : C)

/-- Any eigenvalue seen after applying a linear functor already occurs
on a simple subobject. The functor need not be exact. -/
theorem simple_of_eigenvalue (z : 𝟭 C ≅ 𝟭 C) (X : C) (a : k)
    (h : Module.End.HasEigenvalue (Linear.rightComp k W (F.map (z.hom.app X))) a) :
    ∃ S : C, Simple S ∧ z.hom.app S = a • 𝟙 S := by
  let Z : ∀ A : C, A ⟶ A := fun A => z.hom.app A
  let f : X ⟶ X := Z X - a • 𝟙 X
  have n : ¬ IsZero (kernel f) := by
    intro e
    have := Abelian.mono_of_kernel_ι_eq_zero f (e.eq_of_src _ _)
    have := (LocallyFinite.finite_length (k := k) X).isIso_of_mono f
    obtain ⟨g,hg,ne⟩ := h.exists_hasEigenvector
    have w : g ≫ F.map (Z X) = a • g := Module.End.mem_eigenspace_iff.mp hg
    apply ne
    apply (cancel_mono (F.map f)).mp
    simp only [f,F.map_sub,F.map_smul,F.map_id,Preadditive.comp_sub,w,Linear.comp_smul,
      Category.comp_id,sub_self,zero_comp,smul_zero]
  obtain ⟨S,s,i,mi⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono n
  let j := i ≫ kernel.ι f
  have eq : j ≫ (Z X - a • 𝟙 X) = 0 := by
    change (i ≫ kernel.ι f) ≫ f = _
    rw [Category.assoc,kernel.condition,comp_zero]
  have w : j ≫ Z X = Z S ≫ j := z.hom.naturality j
  rw [Preadditive.comp_sub,w,Linear.comp_smul,Category.comp_id] at eq
  refine ⟨S,s,(cancel_mono j).mp ?_⟩
  change Z S ≫ j = (a • 𝟙 S) ≫ j
  rw [Linear.smul_comp,Category.id_comp,sub_eq_zero.mp eq]

/-- Determinant weight measured on Hom(W,F(X)). -/
def weight {X : C} (f : X ⟶ X) := log χ (LinearMap.det (Linear.rightComp k W (F.map f)))

theorem weight_bound [IsAlgClosed k] (z : 𝟭 C ≅ 𝟭 C) (M : ℚ)
    (b : ∀ S : C, Simple S → ∀ a : k, z.hom.app S = a • 𝟙 S → |log χ a| ≤ M) (X : C) :
    |weight χ F W (z.hom.app X)| ≤ Module.finrank k (W ⟶ F.obj X) * M := by
  let T : Module.End k (W ⟶ F.obj X) := Linear.rightComp k W (F.map (z.hom.app X))
  have sp := IsAlgClosed.splits T.charpoly
  change |log χ (LinearMap.det T)| ≤ _
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits sp,
    ← LinearMap.charpoly_natDegree T,sp.natDegree_eq_card_roots]
  apply (log_prod χ _ M ?_).2
  intro a ha
  obtain ⟨S,s,e⟩ := simple_of_eigenvalue F W z X a
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly T a).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic T).ne_zero).mp ha))
  refine ⟨?_,b S s a e⟩
  rintro rfl
  exact id_nonzero S ((cancel_mono (z.hom.app S)).mp (by rw [e,zero_smul,comp_zero,comp_zero]))


omit [LocallyFinite k C] [F.Additive] [F.Linear k] in
theorem det_ne_zero (k : Type*) [Field k] [Linear k C] {X : C} (f : X ⟶ X) [IsIso f] :
    LinearMap.det (Linear.rightComp k W (F.map f)) ≠ 0 := by
  let e := Linear.homCongr k (Iso.refl W) (asIso (F.map f))
  have eq : Linear.rightComp k W (F.map f) = e.toLinearMap := by
    ext x
    change x ≫ F.map f = (𝟙 W ≫ x) ≫ F.map f
    rw [Category.id_comp]
  rw [eq]
  exact e.isUnit_det'.ne_zero

omit [LocallyFinite k C] [F.Additive] [F.Linear k] in
theorem weight_comp {X : C} (f g : X ⟶ X) [IsIso f] [IsIso g] :
    weight χ F W (f ≫ g) = weight χ F W f + weight χ F W g := by
  have e : Linear.rightComp k W (F.map (f ≫ g)) =
      (Linear.rightComp k W (F.map g)).comp (Linear.rightComp k W (F.map f)) := by
    ext x
    change x ≫ F.map (f ≫ g) = (x ≫ F.map f) ≫ F.map g
    rw [F.map_comp,Category.assoc]
  unfold weight
  rw [e,LinearMap.det_comp,mul_comm,log_mul χ (det_ne_zero F W k f) (det_ne_zero F W k g)]

omit [LocallyFinite k C] [F.Additive] [F.Linear k] in
theorem weight_conj {X Y : C} (s : X ≅ Y) (f : Y ⟶ Y) :
    weight χ F W (s.hom ≫ f ≫ s.inv) = weight χ F W f := by
  let e := Linear.homCongr k (Iso.refl W) (F.mapIso s).symm
  have he : Linear.rightComp k W (F.map (s.hom ≫ f ≫ s.inv)) =
      e.toLinearMap.comp ((Linear.rightComp k W (F.map f)).comp e.symm.toLinearMap) := by
    ext x
    change x ≫ F.map (s.hom ≫ f ≫ s.inv) = (𝟙 W ≫ (𝟙 W ≫ x ≫ F.map s.hom) ≫ F.map f) ≫ F.map s.inv
    simp
  unfold weight
  rw [he,LinearMap.det_conj]

omit [LocallyFinite k C] [F.Additive] in
theorem weight_scalar {a : k} (ne : a ≠ 0) (X : C) :
    weight χ F W (a • 𝟙 X) = Module.finrank k (W ⟶ F.obj X) * log χ a := by
  have eq : Linear.rightComp k W (F.map (a • 𝟙 X)) = a • LinearMap.id := by
    ext x
    change x ≫ F.map (a • 𝟙 X) = a • x
    rw [F.map_smul,F.map_id,Linear.comp_smul,Category.comp_id]
  unfold weight
  rw [eq,LinearMap.det_smul,LinearMap.det_id,mul_one,log_pow χ ne]

end CatLib.Vafa
