/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:56:26 +08:00
-/
module

public import CatLib.LinearAlgebra.ScottEigenbasis

/-! # Determinants on the image of an intertwiner

A sixth power need only be tracked on the simple eigenlines on which it
acts nontrivially. Replace it by the identity on the missing lines and
compute the determinant in the original basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Scott
open Module LinearMap
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι]
omit [FiniteDimensional ℂ V] in
theorem restrict_period (P : Submodule ℂ V) (A : End ℂ V)
    (h : ∀ x ∈ P, A x ∈ P) {n : ℕ} (e : A^n = 1) :
    (A.restrict h)^n = 1 := by
  rw [Module.End.pow_restrict]
  ext x
  simp [e]

omit [FiniteDimensional ℂ V] in
theorem sixth (A D : End ℂ V) (d : D^2 = 1) (t : (D*A)^3 = 1) :
    LinearMap.det (A^6) = 1 := by
  have h := congrArg LinearMap.det (show (D*A)^6 = 1 by
    rw [show 6=3*2 from rfl,pow_mul,t,one_pow])
  have u := congrArg LinearMap.det (show D^6 = 1 by
    rw [show 6=2*3 from rfl,pow_mul,d,one_pow])
  rw [map_pow,map_one] at u
  rwa [map_pow,map_mul,mul_pow,u,one_mul,←map_pow,map_one] at h

omit [Fintype ι] [FiniteDimensional ℂ V] in
theorem coord (b : Basis ι ℂ V) (B : End ℂ V) (u : ι → ℂ)
    (q : ∀ i, B (b i) = u i • b i) (j : ι) (v : V) :
    b.coord j (B v) = u j * b.coord j v := by
  have eq : (b.coord j).comp B = u j • b.coord j := by
    apply b.ext
    intro i
    by_cases h : i=j
    · subst j; simp [q]
    · simp [q,Ne.symm h]
  exact LinearMap.congr_fun eq v

omit [Fintype ι] [FiniteDimensional ℂ V] in
theorem entry_zero (b : Basis ι ℂ V) (A f : End ℂ V) (u : ι → ℂ)
    (q : ∀ i, A (b i) = u i • b i) (a : A*f = f*A) (i j : ι)
    (ne : u j ≠ u i) : b.coord j (f (b i)) = 0 := by
  have e := coord b A u q j (f (b i))
  rw [show A (f (b i)) = f (A (b i)) from LinearMap.congr_fun a _,q,
    map_smul,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr e.symm))).resolve_left
    (sub_ne_zero.mpr ne)

omit [Fintype ι] [FiniteDimensional ℂ V] in
theorem simple_line (b : Basis ι ℂ V) (A f : End ℂ V) (u : ι → ℂ)
    (q : ∀ i, A (b i) = u i • b i) (a : A*f = f*A) (i : ι)
    (single : ∀ j, u j = u i → j = i) :
    f (b i) = b.coord i (f (b i)) • b i := by
  apply b.repr.injective
  ext j
  by_cases h : j=i
  · subst j; simp
  · have e := entry_zero b A f u q a i j (fun p => h (single j p))
    simpa [Ne.symm h] using e

theorem support_det (b : Basis ι ℂ V) (A D f : End ℂ V)
    (d : D^2 = 1) (t : (D*A)^3 = 1) (a : A*f = f*A) (r : D*f = f*D)
    (z : ι → ℂ) (e : ∀ i, (A^6) (b i) = z i • b i)
    (simple : ∀ i, z i ≠ 1 → ∃ c : ℂ, f (b i) = c • b i) :
    ∏ i, (if f (b i) = 0 then 1 else z i) = 1 := by
  let P := LinearMap.range f
  have stable (B : End ℂ V) (h : B*f = f*B) : ∀ x ∈ P, B x ∈ P := by
    rintro _ ⟨y,rfl⟩
    exact ⟨B y,(LinearMap.congr_fun h y).symm⟩
  have ha := stable A a
  have hd := stable D r
  have h : LinearMap.det ((A.restrict ha)^6) = 1 :=
    sixth _ (D.restrict hd) (restrict_period P D hd d)
      (restrict_period P (D*A) (fun x hx => hd _ (ha x hx)) t)
  let w i := if f (b i) = 0 then (1:ℂ) else z i
  let T := b.constr ℂ fun i => w i • b i
  have y (i) : T (b i) = w i • b i := b.constr_basis _ _ i
  have tf : T*f = (A^6)*f := by
    apply b.ext
    intro i
    simp only [Module.End.mul_apply]
    by_cases n : f (b i) = 0
    · simp [n]
    by_cases p : z i = 1
    · have fixed : ∀ v, (A^6) v = v → T v = v := by
        intro v hv
        apply b.repr.injective
        ext j
        have s := coord b _ _ e j v
        rw [hv] at s
        change b.coord j (T v) = b.coord j v
        rw [coord b _ _ y]
        unfold w
        split
        · rw [one_mul]
        · exact s.symm
      have mix : (A^6) (f (b i)) = f (b i) := by
        have s := LinearMap.congr_fun ((show Commute A f from a).pow_left 6).eq (b i)
        simpa only [Module.End.mul_apply,e,p,one_smul] using s
      rw [mix,fixed _ mix]
    obtain ⟨c,hc⟩ := simple i p
    rw [hc,map_smul,map_smul,y,e,show w i = z i by simp [w,n]]
  have eq := tf
  have ht : ∀ x ∈ P, T x ∈ P := by
    rintro _ ⟨x,rfl⟩
    rw [show T (f x) = (A^6) (f x) from LinearMap.congr_fun eq x]
    exact Module.End.pow_apply_mem_of_forall_mem 6 ha _ (show f x ∈ P from ⟨x,rfl⟩)
  have res : T.restrict ht = (A.restrict ha)^6 := by
    rw [Module.End.pow_restrict]
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext (LinearMap.congr_fun eq x)
  have quo : P.mapQ P T ht = 1 := by
    have k : P.mkQ.comp T = P.mkQ := by
      apply b.ext
      intro i
      rw [comp_apply,y,map_smul]
      by_cases p : z i = 1
      · simp [w,p]
      by_cases n : f (b i) = 0
      · simp [w,n]
      obtain ⟨c,hc⟩ := simple i p
      have nc : c ≠ 0 := fun g => n (by rw [hc,g,zero_smul])
      have mem : b i ∈ P := ⟨c⁻¹ • b i,by rw [map_smul,hc,inv_smul_smul₀ nc]⟩
      have ze : P.mkQ (b i) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr mem
      rw [ze,smul_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := P.mkQ_surjective x
    exact LinearMap.congr_fun k v
  rw [← det b T w y,LinearMap.det_eq_det_mul_det P T ht,res,h,quo,map_one,one_mul]


omit [FiniteDimensional ℂ V] [Fintype ι] in
/-- A commuting map can be chosen to kill any prescribed simple eigenline. -/
theorem kill (b : Basis ι ℂ V) (A D : V ≃ₗ[ℂ] V) (u : ι → ℂ)
    (q : ∀ i, A (b i) = u i • b i) (i : ι)
    (single : ∀ j, u j = u i → j = i)
    (large : 2 ≤ finrank ℂ (ker (diff A) ⊓ ker (diff D) : Submodule ℂ _)) :
    ∃ f : End ℂ V, f ≠ 0 ∧ A.toLinearMap*f = f*A.toLinearMap ∧
      D.toLinearMap*f = f*D.toLinearMap ∧ f (b i) = 0 := by
  let P := (ker (diff A) ⊓ ker (diff D) : Submodule ℂ _)
  let L := ((b.coord i).comp (LinearMap.applyₗ (R:=ℂ) (M₂:=V) (b i))).comp P.subtype
  have h : ¬Function.Injective L := by
    intro inj
    have e := L.finrank_le_finrank_of_injective inj
    rw [Module.finrank_self] at e
    exact (by decide : ¬2 ≤ 1) (large.trans e)
  obtain ⟨f,hf,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp h)
  have a := (mem_fixed A _).mp f.property.1
  refine ⟨f.val,fun t => ne (Subtype.ext t),a,(mem_fixed D _).mp f.property.2,?_⟩
  have z : b.coord i (f.val (b i)) = 0 := hf
  rw [simple_line b _ _ u q a i single,z,zero_smul]

end CatLib.Scott
