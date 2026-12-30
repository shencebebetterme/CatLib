/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:52:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeCoefficientAction
public import CatLib.FusionCategory.Frobenius.CurveInertia

/-! # Transport of points and inertia by coefficient Frobenius

Conjugation is taken in pullback order. Changing the base map of a
curve keeps the parameter field, valuation and local inertia element.
No lift of the coefficient automorphism to this field is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
    {C : Constants P k} {D : MvPolynomial J k} {t e : ℕ} [Fact t.Prime] [CharP k t]
namespace PrimeAction
variable (T : PrimeAction C t)

omit [Finite k] in
theorem change_exists (g : P.G) :
    ∃ h : P.G, ∀ s, T.f (h • s) = g • T.f s := by
  let j := algebraMap P.S (FractionRing P.S)
  obtain ⟨h,e⟩ := P.transitive ((j.comp (MulSemiringAction.toRingHom _ _ g)).comp T.f)
    (j.comp T.f) (by
      intro a
      change j (g • T.f (algebraMap _ _ a)) = j (T.f (algebraMap _ _ a))
      rw [T.base,P.base])
  exact ⟨h,fun s => IsFractionRing.injective P.S _ (e s)⟩

def shift (g : P.G) := (T.change_exists g).choose

omit [Finite k] in
theorem moves (g : P.G) (s) : T.f (T.shift g • s) = g • T.f s :=
  (T.change_exists g).choose_spec _

omit [Finite k] in
theorem iterate (n : ℕ) (g : P.G) (s : P.S) :
    (T.f^n) (T.shift^[n] g • s) = g • (T.f^n) s := by
  rw [RingHom.coe_pow]
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply' T.shift,T.moves,ih,
      Function.iterate_succ_apply]

omit [Finite k] in
theorem shift_inertia (fixed : coefficients J k t D = D)
    (g : P.G) (m : g ∈ P.inertia D) : T.shift g ∈ P.inertia D := by
  obtain ⟨F,field,y,nz,e⟩ := m
  refine ⟨F,field,y.comp T.f,?_,fun s => ?_⟩
  · rw [RingHom.comp_apply,T.base,fixed]
    exact nz
  rw [RingHom.comp_apply,RingHom.comp_apply,T.moves,e]

omit [Finite k] in
theorem shift_curve (fixed : coefficients J k t D = D)
    (g : P.G) (m : g ∈ P.curveInertia D) : T.shift g ∈ P.curveInertia D := by
  obtain ⟨K,field,h,x,y,v,a,nz,b,nt,u,z,e⟩ := m
  refine ⟨K,field,h,x.comp (coefficients J k t),y.comp T.f,v,a,?_,fun r => ?_,nt,u,z,fun s => ?_⟩
  · rw [RingHom.comp_apply,fixed]
    exact nz
  · rw [RingHom.comp_apply,T.base,b,RingHom.comp_apply]
  rw [RingHom.comp_apply,RingHom.comp_apply,T.moves,e]

theorem shift_degree (g : P.G) : C.degree (T.shift g) = C.degree g := by
  apply C.unique
  intro x
  apply T.inj
  rw [C.acts,T.moves,T.constant,← C.acts,map_pow,T.constant]

variable {A : Type} [Group A] {π : P.G →* A}

omit [Finite k] in
theorem eq_of_action (u : P.Unramified D π) (nz : D ≠ 0) {a b : P.G}
    (h : ∀ s : P.S, a • s = b • s) : π a = π b := by
  let j := algebraMap P.S (FractionRing P.S)
  have ne : j (algebraMap _ _ D) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P.S _)).mpr
      ((map_ne_zero_iff _ P.injective).mpr nz)
  exact u.eq ne fun s => congrArg j (h s)

omit [Finite k] in
theorem iterate_conjugate (u : P.Unramified D π) (nz : D ≠ 0)
    {a : P.G} (act : ∀ s, a • s = (T.f^e) s) (g : P.G) :
    π (T.shift^[e] g) = (π a)⁻¹ * π g * π a := by
  rw [← map_inv,← map_mul,← map_mul]
  apply eq_of_action u nz
  intro s
  apply MulAction.injective a
  dsimp only
  rw [act,T.iterate,mul_smul,mul_smul,smul_inv_smul,act]

variable (u : P.Unramified D π) (nz : D ≠ 0)

def projectShift : P.G →* A where
  toFun g := π (T.shift g)
  map_one' := (eq_of_action u nz (a := T.shift 1) (b := 1) (fun s => T.inj
    (by rw [T.moves,one_smul,one_smul]))).trans (map_one π)
  map_mul' g b := (eq_of_action u nz (a := T.shift (g*b)) (b := T.shift g * T.shift b)
    (fun s => T.inj (by rw [T.moves,mul_smul,mul_smul,T.moves,T.moves]))).trans (map_mul π _ _)

omit [Finite k] in
theorem continuous_shift [TopologicalSpace A] (c : Continuous π) :
    Continuous (T.projectShift u nz) := by
  let I := {p : P.G × P.G | ∀ s, T.f (p.2 • s) = p.1 • T.f s}
  have closed : IsClosed I := by
    unfold I
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro s
    have a := ((P.locally s).comp_continuous (continuous_snd (X := P.G))).comp T.f
    have b := (P.locally (T.f s)).comp_continuous (continuous_fst (Y := P.G))
    have h := ((a.prodMk b).comp fun z => z.1 - z.2).isClosed_fiber 0
    simpa only [Function.comp_def,sub_eq_zero] using h
  rw [continuous_iff_isClosed]
  intro S cl
  have e : T.projectShift u nz ⁻¹' S = Prod.fst '' (I ∩ (π ∘ Prod.snd) ⁻¹' S) := by
    ext g
    constructor
    · intro m
      exact ⟨(g,T.shift g),⟨T.moves g,m⟩,rfl⟩
    rintro ⟨⟨g,b⟩,⟨h,m⟩,rfl⟩
    have q : T.projectShift u nz g = π b := eq_of_action u nz
      (fun s => T.inj ((T.moves g s).trans (h s).symm))
    rw [Set.mem_preimage,q]
    exact m
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (closed.inter (cl.preimage (c.comp continuous_snd)))

omit [Finite k] in
theorem on_fundamental (nz : D ≠ 0) (fixed : coefficients J k t D = D) :
    ∃ h : P.Fundamental D →* P.Fundamental D, Continuous h ∧
      ∀ g, h (P.project D g) = P.project D (T.shift g) := by
  let v := P.unramified D
  have p : P.Unramified D (T.projectShift v nz) :=
    fun g m => v _ (T.shift_inertia fixed g m)
  exact p.factor (T.continuous_shift v nz (P.continuous_project _))

end PrimeAction
end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
