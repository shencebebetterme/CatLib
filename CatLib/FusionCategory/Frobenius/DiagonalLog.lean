/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:22:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LogCharacter
public import CatLib.FusionCategory.Frobenius.NormalCocycle
public import CatLib.FusionCategory.Frobenius.IntegralTriangle
public import CatLib.FusionCategory.Frobenius.AffineTriangle

/-! # Logarithmic cocycles for virtually diagonal representations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open groupCohomology Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G Q V ι : Type} [Group G] [Group Q] [AddCommGroup V] [Module ℂ V]

theorem QuasiUnipotent.power {ρ : Representation ℂ G V} {g : G}
    (h : QuasiUnipotent ρ g) (m : ℕ) : QuasiUnipotent ρ (g^m) := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨k,hk,?_⟩
  rw [← pow_mul,mul_comm,pow_mul,map_pow,← geom_sum_mul]
  apply Commute.isNilpotent_mul_left _ h
  apply Commute.sum_left
  intro i _
  exact ((Commute.refl _).pow_left i).sub_right (Commute.one_right _)

namespace Diagonal

variable (e : Basis ι ℂ V)

def entry (A : End ℂ V) (i : ι) := e.coord i (A (e i))

def Aligned (A : End ℂ V) := ∀ i, A (e i) = entry e A i • e i

def logEnd (L : LogCharacter) (A : End ℂ V) : End ℂ V :=
  e.constr ℂ fun i => L.val (entry e A i) • e i

theorem coord {A : End ℂ V} (h : Aligned e A) (i : ι) (v : V) :
    e.coord i (A v) = entry e A i * e.coord i v := by
  have eq : (e.coord i).comp A = entry e A i • e.coord i := by
    apply e.ext
    intro j
    simp only [LinearMap.comp_apply,h j,map_smul,LinearMap.smul_apply,smul_eq_mul]
    by_cases ij : i = j
    · rw [ij]
    simp [Basis.coord_apply,ij]
  exact LinearMap.congr_fun eq v

theorem logEnd_basis (L : LogCharacter) (A : End ℂ V) (i : ι) :
    logEnd e L A (e i) = L.val (entry e A i) • e i :=
  Basis.constr_basis _ _ _ _

theorem logEnd_eigen (L : LogCharacter) {A : End ℂ V} (h : Aligned e A)
    {v : V} {a : ℂ} (hv : A v = a • v) : logEnd e L A v = L.val a • v := by
  apply e.ext_elem_iff.mpr
  intro i
  have t := coord e h i v
  rw [hv,map_smul,smul_eq_mul] at t
  have h' : Aligned e (logEnd e L A) := by
    intro j
    rw [entry,logEnd_basis]
    simp
  change e.coord i (logEnd e L A v) = e.coord i (L.val a • v)
  rw [coord e h',entry,logEnd_basis,map_smul,map_smul]
  by_cases nz : e.coord i v = 0
  · simp [nz]
  rw [mul_right_cancel₀ nz t]
  simp

variable (ρ : Representation ℂ G V) (q : G →* Q)
  (diag : ∀ g ∈ q.ker, Aligned e (ρ g))

include diag in
theorem entry_ne (g : G) (hg : g ∈ q.ker) (i : ι) : entry e (ρ g) i ≠ 0 := by
  intro z
  have h := congrArg (ρ g⁻¹) (diag g hg i)
  rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,z,zero_smul,map_zero] at h
  exact e.ne_zero i h

include diag in
theorem exists_log [Finite Q] (onto : Function.Surjective q) (L : LogCharacter) :
    ∃ b : cocycles₁ (Rep.of (ρ.linHom ρ)), ∀ g ∈ q.ker, b g = logEnd e L (ρ g) := by
  apply extend_normal q onto (Rep.of (ρ.linHom ρ)) (fun g => logEnd e L (ρ g))
  · intro x hx y hy
    apply e.ext
    intro i
    rw [LinearMap.add_apply,logEnd_basis e L (ρ x),logEnd_basis e L (ρ y),logEnd_eigen e L (diag _ (q.ker.mul_mem hx hy))
      (show ρ (x*y) (e i) = (entry e (ρ x) i * entry e (ρ y) i) • e i by
        rw [map_mul,End.mul_apply,diag _ hy,map_smul,diag _ hx,smul_smul,mul_comm]),
      L.mul (entry_ne e ρ q diag _ hx i) (entry_ne e ρ q diag _ hy i),add_smul]
  · intro g x hx
    apply e.ext
    intro i
    let y := g*x*g⁻¹
    have hy : y ∈ q.ker := (inferInstance : q.ker.Normal).conj_mem _ hx _
    have ev : ρ x (ρ g⁻¹ (e i)) = entry e (ρ y) i • ρ g⁻¹ (e i) := by
      rw [← End.mul_apply,← map_mul,show x*g⁻¹ = g⁻¹*y by unfold y; group,
        map_mul,End.mul_apply,diag _ hy,map_smul]
    change logEnd e L (ρ y) (e i) = ρ g (logEnd e L (ρ x) (ρ g⁻¹ (e i)))
    rw [logEnd_basis,logEnd_eigen e L (diag _ hx) ev,map_smul,← End.mul_apply,← map_mul,
      mul_inv_cancel,map_one,End.one_apply]

include diag in
theorem rigid_entry [Finite Q] (onto : Function.Surjective q) {S : Set G}
    (quasi : ∀ g ∈ S, QuasiUnipotent ρ g) (rig : Parabolic S (Rep.of (ρ.linHom ρ)))
    (g : G) (hg : g ∈ q.ker) (i : ι) :
    ∃ m : ℕ, 0 < m ∧ entry e (ρ g) i ^ m = 1 := by
  have nz := entry_ne e ρ q diag _ hg i
  apply LogCharacter.detects nz
  intro L
  obtain ⟨b,hb⟩ := exists_log e ρ q diag onto L
  have van : H1π _ b = 0 := by
    apply rig
    intro x hx
    let m := orderOf (q x)
    have kernel : x ^ m ∈ q.ker := by
      rw [MonoidHom.mem_ker,map_pow]; exact pow_orderOf_eq_one _
    apply AffineTriangle.exact_at _ (orderOf_pos (q x)) b x
    rw [hb _ kernel]
    apply e.ext
    intro j
    obtain ⟨k,hk,eq⟩ := (Reflection.quasi_cyclotomic ρ ((quasi _ hx).power m) _
      _ (e.ne_zero j) (diag _ kernel j)).exists_pow_eq_one
    rw [logEnd_basis,L.torsion hk eq,zero_smul,LinearMap.zero_apply]
  obtain ⟨u,hu⟩ := (H1π_eq_zero_iff b).mp van
  have eq : ρ.linHom ρ g u - u = logEnd e L (ρ g) := (congrFun hu g).trans (hb _ hg)
  have ev := LinearMap.congr_fun eq (ρ g (e i))
  change ρ g (u (ρ g⁻¹ (ρ g (e i)))) - u (ρ g (e i)) = logEnd e L (ρ g) (ρ g (e i)) at ev
  rw [← End.mul_apply (ρ g⁻¹),← map_mul,inv_mul_cancel,map_one,End.one_apply,
    diag _ hg,map_smul,map_smul,logEnd_basis] at ev
  have t := congrArg (e.coord i) ev
  rw [map_sub,coord e (diag _ hg),map_smul,smul_eq_mul,sub_self,map_smul,map_smul] at t
  simpa [nz] using t.symm

end Diagonal
end CatLib.Frobenius.External
