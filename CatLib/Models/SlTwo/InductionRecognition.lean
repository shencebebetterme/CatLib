/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:50:05 +08:00
-/
module

public import CatLib.Models.SlTwo.InductionGram
public import CatLib.Models.SlTwo.ModulePresentation
public import CatLib.FusionCategory.Morita.CommutativeAlgebras

/-! # Recovering the regular vertex from the induction Gram matrix

If a nonnegative integral Gram factor has an integral left inverse,
it describes the induction matrix up to a permutation of columns.
Induction intertwines the two actions of the fusion ring, so the
same permutation matches the entire action. Its vacuum row identifies
the regular vertex, which in turn determines the algebra structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory MonoidalLeftAction Matrix
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
variable {k : ℕ}

section
variable (A : SU2 k) [MonObj A] (sa : IsSeparableAlgebraObject A)
    [Simple (RightModules.regular A)]
local notation "J" => SimpleClass (RightModules A)
local notation "M" => moduleActionMatrix (M:=RightModules A) ℂ
local notation "r" => SimpleClass.of (RightModules.regular A)

include sa

theorem induction_column (i : Weight k) (s : J) :
    inductionMatrix A i s = M (line k i) s r :=
  (RightModules.moduleActionMatrix_regular_column ℂ A sa _ s).symm

theorem induction_vacuum (s : J) :
    inductionMatrix A 0 s = if s = r then 1 else 0 := by
  let := RightModules.linearModuleCategory ℂ A
  rw [induction_column A sa]
  change M (𝟙_ (SU2 k)) s r = _
  rw [moduleActionMatrix_unit,Matrix.one_apply]

theorem induction_action [Fintype J] (i : Weight k) (X : SU2 k) (t : J) :
    ∑ s, inductionMatrix A i s * M X t s =
      ∑ l : Weight k, (Module.finrank ℂ (line k l ⟶ X ⊗ line k i) : ℤ) * inductionMatrix A l t := by
  let := RightModules.linearModuleCategory ℂ A
  let := SimpleClass.fintype ℂ (SU2 k)
  have v := moduleActionMatrix_tensor ℂ (RightModules.semisimple_of_fusion ℂ sa) X (line k i)
  rw [moduleActionMatrix_expand,← Equiv.sum_comp (labels k)] at v
  simp_rw [induction_column A sa]
  calc
    _ = (M X * M (line k i)) t r := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    _ = _ := by
      rw [← v,Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      let e : (labels k j).rep ≅ line k j := SimpleClass.repOfIso _
      rw [Matrix.smul_apply,zsmul_eq_mul,Int.cast_id,(Linear.homCongr ℂ e (Iso.refl _)).finrank_eq]
      exact congrArg (_ * ·) (congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl t.rep)
        ((actionRight (SU2 k) (r).rep).mapIso e)).finrank_eq)

end

section
variable {r : ℕ} (H : Matrix (Weight k) (Fin r) ℤ) (L : Matrix (Fin r) (Weight k) ℤ)
    (left : L * H = 1) (A B : Mon (SU2 k))
    (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X)
    [Simple (RightModules.regular A.X)] [Simple (RightModules.regular B.X)]
    (a : Fin r ≃ SimpleClass (RightModules A.X)) (b : Fin r ≃ SimpleClass (RightModules B.X))
    (ha : ∀ i j, inductionMatrix A.X i (a j) = H i j)
    (hb : ∀ i j, inductionMatrix B.X i (b j) = H i j)

include ha hb sa sb

include left in
theorem action_of_induction (X : SU2 k) (t s : Fin r) :
    moduleActionMatrix ℂ X (b t) (b s) = moduleActionMatrix ℂ X (a t) (a s) := by
  let := RightModules.finiteAbelian_of_separable ℂ A.X sa
  let := RightModules.finiteAbelian_of_separable ℂ B.X sb
  let := SimpleClass.fintype ℂ (RightModules A.X)
  let := SimpleClass.fintype ℂ (RightModules B.X)
  let v (u : Fin r) := moduleActionMatrix ℂ X (a t) (a u)
  let w (u : Fin r) := moduleActionMatrix ℂ X (b t) (b u)
  have eq : H *ᵥ w = H *ᵥ v := by
    funext i
    have p := induction_action A.X sa i X (a t)
    have q := induction_action B.X sb i X (b t)
    rw [← Equiv.sum_comp a] at p
    rw [← Equiv.sum_comp b] at q
    simp only [ha] at p
    simp only [hb] at q
    exact q.trans p.symm
  have v' := congrArg (L.mulVec) eq
  rw [mulVec_mulVec,mulVec_mulVec,left,one_mulVec,one_mulVec] at v'
  exact congrFun v' s

theorem regular_of_induction :
    (a.symm.trans b) (SimpleClass.of (RightModules.regular A.X)) =
      SimpleClass.of (RightModules.regular B.X) := by
  let i := a.symm (SimpleClass.of (RightModules.regular A.X))
  have eq := (hb 0 i).trans (ha 0 i).symm
  rw [induction_vacuum A.X sa,induction_vacuum B.X sb,show a i = _ from a.apply_symm_apply _,
    ite_eq_left rfl] at eq
  change b i = _
  split at eq <;> first | assumption | contradiction

end

/-- A split nonnegative Gram factor makes the algebra determined by its
underlying object among connected separable algebras. -/
theorem iso_of_induction_factor (hk : 1 ≤ k) {A B : Mon (SU2 k)}
    (sa : IsSeparableAlgebraObject A.X) (ca : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1)
    (sb : IsSeparableAlgebraObject B.X) (cb : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ B.X) = 1)
    (u : A.X ≅ B.X) {r : ℕ} (H : Matrix (Weight k) (Fin r) ℤ)
    (L : Matrix (Fin r) (Weight k) ℤ) (left : L * H = 1) (pos : ∀ i j, 0 ≤ H i j)
    (gram : ∀ i j, (H * Hᵀ) i j =
      ∑ a : Weight k, (Module.finrank ℂ (line k a ⟶ A.X) : ℤ) * fusion k j a i) :
    Nonempty (A ≅ B) := by
  let := RightModules.finiteAbelian_of_separable ℂ A.X sa
  let := RightModules.finiteAbelian_of_separable ℂ B.X sb
  let := SimpleClass.fintype ℂ (RightModules A.X)
  let := SimpleClass.fintype ℂ (RightModules B.X)
  have g₁ : inductionMatrix A.X * (inductionMatrix A.X)ᵀ = H * Hᵀ :=
    Matrix.ext fun i j => (induction_gram A.X sa i j).trans (gram i j).symm
  have g₂ : inductionMatrix B.X * (inductionMatrix B.X)ᵀ = H * Hᵀ := by
    ext i j
    rw [induction_gram B.X sb,gram]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(Linear.homCongr ℂ (Iso.refl _) u).finrank_eq]
  obtain ⟨a,ha⟩ := IntegralGram.equiv _ H L g₁ left (inductionMatrix_dom A.X)
    (fun _ _ => Int.natCast_nonneg _) pos
  obtain ⟨b,hb⟩ := IntegralGram.equiv _ H L g₂ left (inductionMatrix_dom B.X)
    (fun _ _ => Int.natCast_nonneg _) pos
  let := RightModules.linearModuleCategory ℂ A.X
  let := RightModules.linearModuleCategory ℂ B.X
  let ss := RightModules.semisimple_of_fusion ℂ sa
  let tt := RightModules.semisimple_of_fusion ℂ sb
  let := RightModules.simple_regular_of_finrank_one ℂ A.X (ss _) ca
  let := RightModules.simple_regular_of_finrank_one ℂ B.X (tt _) cb
  let x := SimpleClass.of (RightModules.regular A.X)
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨x⟩
  let e := a.symm.trans b
  have matchX (X : SU2 k) (i j : SimpleClass (RightModules A.X)) :
      moduleActionMatrix ℂ X (e j) (e i) = moduleActionMatrix ℂ X j i := by
    obtain ⟨s,rfl⟩ := a.surjective i
    obtain ⟨t,rfl⟩ := a.surjective j
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact action_of_induction H L left A B sa sb a b ha hb X t s
  obtain ⟨E,hE⟩ := (data k).spinHalf_recognition hk ss tt
    (RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sa ca)
    (RightModules.indecomposable_of_separable_of_finrank_one ℂ B.X sb cb) e (matchX _)
  have reg : e x = SimpleClass.of (RightModules.regular B.X) :=
    regular_of_induction H A B sa sb a b ha hb
  refine RightModules.iso_of_regular sa ca sb cb u E ?_
  exact E.toFunctor.mapIso (SimpleClass.repOfIso _).symm ≪≫ (hE x).some ≪≫
    eqToIso (congrArg SimpleClass.rep reg) ≪≫ SimpleClass.repOfIso _

/-- For a multiplicity-free support it suffices to compute the fusion sums
over that support. The second algebra need not be commutative. -/
theorem iso_of_induction_support (hk : 1 ≤ k) (A : Mon (SU2 k))
    (sa : IsSeparableAlgebraObject A.X) (ca : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1)
    {s : Finset ℕ} (sup : ∀ a, Module.finrank ℂ (line k a ⟶ A.X) =
      if a.val ∈ s then 1 else 0) {r : ℕ}
    (H : Matrix (Weight k) (Fin r) ℤ) (L : Matrix (Fin r) (Weight k) ℤ)
    (left : L * H = 1) (pos : ∀ i j, 0 ≤ H i j)
    (gram : ∀ i j, (H * Hᵀ) i j =
      ∑ a ∈ Finset.univ.filter (fun a : Weight k => a.val ∈ s), (fusion k j a i : ℤ))
    (B : Mon (SU2 k)) (sb : IsSeparableAlgebraObject B.X)
    (cb : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ B.X) = 1) (e : Nonempty (B.X ≅ A.X)) :
    Nonempty (B ≅ A) := by
  obtain ⟨u⟩ := e
  exact ⟨(iso_of_induction_factor hk sa ca sb cb u.symm H L left pos
    (fun i j => (gram i j).trans (induction_gram_sum_support A.X sup i j).symm)).some.symm⟩

end CatLib.SlTwo.SU2
