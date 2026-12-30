/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:47:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticGroup

/-! # Simultaneous arithmetic descent at a good coefficient prime

One finite extension of constants, measured by a common Frobenius
period, suffices for the whole discrete character family. Each source
system is continuous on the resulting arithmetic group, with finite
determinant and the original geometric restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {G P V : Type} [Group G] [Group P] [TopologicalSpace P]
  [AddCommGroup V] [Module ℂ V] {p : ℕ} [Fact p.Prime]
  {κ : ℂ →+* PadicAlgCl p} {φ : P ≃ₜ* P}
  {σ : Representation ℂ P V} {T : Representation ℂ ProInt V}

private theorem closed_equal {X : Type} [TopologicalSpace X] {u v : X → V}
    (hu : PlaceContinuous κ u) (hv : PlaceContinuous κ v) :
    IsClosed {x | u x = v x} := by
  have e : {x | u x = v x} = ⋂ f : Dual ℂ V, {x | κ (f (u x)) = κ (f (v x))} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq]
    refine ⟨fun h f => by rw [h],fun h => ?_⟩
    by_contra ne
    obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr ne)
    rw [map_sub,κ.injective (h f),sub_self] at hf
    exact zero_ne_one hf
  rw [e]
  exact isClosed_iInter fun f => isClosed_eq (hu f) (hv f)

variable [FiniteDimensional ℂ V]

theorem FrobeniusOperator.compatible (h : FrobeniusOperator σ κ φ T)
    (c : PlaceContinuous κ σ) (A : ArithmeticAction φ) (z : ProInt) (x : P) :
    T z * σ x = σ (A.act z x) * T z := by
  suffices ∀ y, T z * σ y = σ (A.act z y) * T z from this x
  apply proInt_induction (C := fun w => ∀ y, T w * σ y = σ (A.act w y) * T w)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun y => closed_equal (h.cont.mul (.const _))
      ((c.comp (A.cont.comp (continuous_id.prodMk (continuous_const (y := y))))).mul h.cont)
  · intro y
    rw [map_one,map_one,one_mul,mul_one]
    rfl
  · intro a b ha hb y
    rw [map_mul,map_mul,MulAut.mul_apply,mul_assoc,hb,← mul_assoc,ha,mul_assoc]
  · intro a ha y
    have e := ha (A.act a⁻¹ y)
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one] at e
    change T a * σ (A.act a⁻¹ y) = σ y * T a at e
    calc
      _ = T a⁻¹ * (σ y * T a) * T a⁻¹ := by
        rw [mul_assoc, mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by
        rw [← e,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  intro y
  rw [A.gen]
  exact h.intertwines y

/-- A continuous arithmetic system of finite determinant extending the
specified discrete geometric representation. -/
structure Source (s : G →* P) (κ : ℂ →+* PadicAlgCl p)
    (π : Representation ℂ G V) (ρ : Representation ℂ P V) : Prop where
  restrict : pull ρ s = π
  cont : ContinuousAtPlace κ ρ
  det : determinantFinite ρ

theorem arithmetic_extension (h : Geometric κ σ) (t : FrobeniusOperator σ κ φ T)
    (A : ArithmeticAction φ) :
    ∃ ρ : Representation ℂ A.Total V, Source A.embed κ σ ρ := by
  let ρ : Representation ℂ A.Total V := {
    toFun a := σ (A.left a) * T (A.right a)
    map_one' := by
      change σ 1 * T 1 = 1
      rw [map_one,map_one,mul_one]
    map_mul' a b := by
      rw [A.mul_left,map_mul,map_mul,map_mul,mul_assoc,← mul_assoc (σ (A.act _ _)),
        ← t.compatible h.cont A,mul_assoc,mul_assoc] }
  refine ⟨ρ,MonoidHom.ext fun a => ?_,
    (h.cont.comp A.continuous_left).mul (t.cont.comp A.continuous_right),?_⟩
  · change σ a * T 1 = σ a
    rw [map_one,mul_one]
  apply h.det.subset
  rintro _ ⟨a,rfl⟩
  refine ⟨A.left a,?_⟩
  change LinearMap.det (σ _) = LinearMap.det (σ _ * T _)
  rw [map_mul,t.det,mul_one]

variable {r : ℕ} {S : Set G} [Group.FG G]

theorem GoodPrime.descent (good : GoodPrime V S r p) (hr : 0 < r)
    (ι : ℂ ≃+* PadicAlgCl p) (φ : Companion.geometric S r ≃ₜ* Companion.geometric S r)
    (A : ArithmeticAction (frobeniusPower φ (period V S r)))
    {π : Representation ℂ G V} (adm : Admissible S r π) :
    ∃ ρ : Representation ℂ A.Total V, Source (A.embed.comp (project S r)) ι.toRingHom π ρ := by
  obtain ⟨τ,h,e⟩ := good.geometric hr ι adm
  obtain ⟨T,t⟩ := exists_operator hr φ h
  obtain ⟨ρ,c⟩ := arithmetic_extension h t A
  exact ⟨ρ,⟨(congrArg (fun a => pull a (project S r)) c.restrict).trans e,c.cont,c.det⟩⟩

variable (V S) in
theorem simultaneous_descent (hr : 0 < r) (n : ℕ)
    (φ : Companion.geometric S r ≃ₜ* Companion.geometric S r) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p)
      (A : ArithmeticAction (frobeniusPower φ (period V S r))), n < p ∧
      ∀ π : Representation ℂ G V, Admissible S r π →
        ∃ ρ : Representation ℂ A.Total V, Source (A.embed.comp (project S r)) ι.toRingHom π ρ := by
  obtain ⟨p,hp,hn,h⟩ := exists_good V S hr n
  obtain ⟨ι⟩ := padic_iso p
  obtain ⟨A⟩ := ArithmeticAction.exists_of_dense (project S r) (project_dense S r)
    (frobeniusPower φ (period V S r))
  exact ⟨p,hp,ι,A,hn,fun _ => h.descent hr ι φ A⟩

end CatLib.Frobenius.External.Companion
