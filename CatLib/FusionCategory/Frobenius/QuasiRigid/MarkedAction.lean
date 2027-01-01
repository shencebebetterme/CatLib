/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:09:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalComparison
public import CatLib.FusionCategory.Frobenius.QuasiRigid.TwistCharacters
public import CatLib.FusionCategory.Frobenius.ReductionDescent

/-! # Local conditions under Frobenius on the tame group
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module adicCocycles Deformation
variable {G B V : Type} [Group G] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] {S : Set G} {D : Set B} {r p q : ℕ}
  {φ : B ≃ₜ* B} {α : Representation ℂ B V}

theorem adicCocycles.ExactAt.of_power {K : Type} [NormedField K] {κ : ℂ →+* K}
    {z : adicCocycles κ α} {x : B} (c : PlaceContinuous κ α)
    (h : ExactAt z (x^r)) (hr : 0 < r) : ExactAt z x := by
  obtain ⟨v,hv⟩ := h
  let w := z - delta c v
  have e : eval (x^r) w = 0 := sub_eq_zero.mpr hv
  obtain ⟨u,hu⟩ := AffineTriangle.exact_at (Rep.of α) hr w.val x e
  change eval x z - (α x v - v) = α x u - u at hu
  refine ⟨u+v,?_⟩
  rw [sub_eq_iff_eq_add.mp hu,map_add]
  abel

/-- Positive powers suffice, and may vary among the markings. -/
def MarkedAction (φ : B ≃ₜ* B) (D : Set B) : Prop :=
  ∀ x ∈ D, ∃ (b : B) (n : ℕ), 0 < n ∧ φ x = b*x^n*b⁻¹

theorem MarkedAction.power (h : MarkedAction φ D) (m : ℕ) :
    MarkedAction (frobeniusPower φ m) D := by
  intro x hx
  induction m with
  | zero => exact ⟨1,1,one_pos,by rw [pow_one,one_mul,inv_one,mul_one]; rfl⟩
  | succ m ih =>
    obtain ⟨a,u,hu,e⟩ := h _ hx
    obtain ⟨b,v,hv,f⟩ := ih
    refine ⟨frobeniusPower φ m a * b,v*u,Nat.mul_pos hv hu,?_⟩
    change frobeniusPower φ m (φ x) = _
    rw [e,map_mul,map_mul,map_pow,map_inv,f,conj_pow,← pow_mul,mul_inv_rev]
    group

theorem LocalRigid.precomp {K : Type} [NormedField K] {κ : ℂ →+* K}
    (h : LocalRigid κ α D) (c : PlaceContinuous κ α) (act : MarkedAction φ D) :
    LocalRigid κ (pull α φ.toMulEquiv.toMonoidHom) D := by
  apply localRigid_iff.mpr
  intro z loc
  let f : CoefficientMap φ.symm.toMulEquiv.toMonoidHom
      (pull α φ.toMulEquiv.toMonoidHom) α :=
    ⟨φ.symm.continuous,LinearMap.id,fun x y => congrArg (fun a => α a y) (φ.apply_symm_apply x)⟩
  have t : ∀ x ∈ D, ExactAt (f.cocycle κ z) x := by
    intro x hx
    obtain ⟨b,n,hn,e⟩ := act _ hx
    apply ExactAt.of_power c _ hn
    obtain ⟨v,hv⟩ := (loc _ hx).conjugate (φ.symm b)⁻¹
    have eq : φ.symm (x^n) = (φ.symm b)⁻¹*x*((φ.symm b)⁻¹)⁻¹ := by
      apply φ.injective
      rw [inv_inv,φ.apply_symm_apply,map_mul,map_mul,map_inv,φ.apply_symm_apply,e]
      group
    refine ⟨v,?_⟩
    change eval (φ.symm (x^n)) z = _
    rw [eq,hv,← eq]
    change α (φ (φ.symm (x^n))) v - v = _
    rw [φ.apply_symm_apply]
  obtain ⟨v,hv⟩ := (class_zero _).mp (localRigid_iff.mp h _ t)
  refine (class_zero _).mpr ⟨v,fun g => ?_⟩
  have e : α (φ g) v - v = eval (φ.symm (φ g)) z := hv (φ g)
  rwa [φ.symm_apply_apply] at e


variable [FiniteDimensional ℂ V] [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl p}
  [T2Space B] [IsTopologicalGroup B] {s : completion G →* B}

/-- Rigid geometric systems with a quasi-unipotent local exponent. -/
structure MarkedRigid (κ : ℂ →+* PadicAlgCl p) (D : Set B) (r : ℕ)
    (α : Representation ℂ B V) : Prop where
  cont : PlaceContinuous κ α
  irr : α.IsIrreducible
  det : determinantFinite α
  power : ∀ x ∈ D, IsNilpotent (α (x^r) - 1)
  rig : LocalRigid κ (α.linHom α) D

omit [T2Space B] in
theorem MarkedRigid.precomp (h : MarkedRigid κ.toRingHom D r α) (act : MarkedAction φ D) :
    MarkedRigid κ.toRingHom D r (pull α φ.toMulEquiv.toMonoidHom) := by
  refine ⟨h.cont.comp φ.continuous,irreducible_pull_dense h.cont φ.surjective.denseRange h.irr,
    h.det.pull _,?_,by rw [pull_linHom]; exact h.rig.precomp h.cont.linHom act⟩
  intro x hx
  obtain ⟨b,n,_,eq⟩ := act _ hx
  change IsNilpotent (α (φ (x^r)) - 1)
  rw [map_pow,eq,conj_pow,← pow_mul,mul_comm n,pow_mul]
  exact unipotent_conjugate (by rw [map_pow]; exact unipotent_power (h.power x hx) n) b

omit [T2Space B] [IsTopologicalGroup B] in
theorem Comparison.full_dense (u : Comparison q s) : DenseRange (s.comp (incl G)) :=
  u.onto.denseRange.comp (incl_dense G) u.cont

theorem OnCovers.marked_iff [Group.FG G] (h : OnCovers q s) (u : Comparison q s)
    (cop : p.Coprime q) (c : PlaceContinuous κ.toRingHom α) :
    QuasiAdmissible S r (pull α (s.comp (incl G))) ↔
      MarkedRigid κ.toRingHom (s.comp (incl G) '' S) r α := by
  have b := h.parabolic_iff u cop c.linHom S
  rw [← pull_linHom] at b
  constructor
  · intro a
    refine ⟨c,irreducible_of_pull _ a.irr,det_of_pull_dense c u.full_dense a.det,?_,b.mp a.rig⟩
    rintro _ ⟨x,m,rfl⟩
    rw [← map_pow]
    exact a.power x m
  intro a
  refine ⟨irreducible_pull_dense c u.full_dense a.irr,a.det.pull _,?_,b.mpr a.rig⟩
  intro x m
  change IsNilpotent (α ((s.comp (incl G)) (x^r)) - 1)
  rw [map_pow]
  exact a.power _ ⟨x,m,rfl⟩

end CatLib.Frobenius.External.Companion
