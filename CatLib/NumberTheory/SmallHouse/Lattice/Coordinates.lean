/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:45:46 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Pure

/-! # Integral coordinates for the two real lattices of rank 24 -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
open Harmonic
variable {x : ℂ}

def ζ := vertex 420
theorem prim : IsPrimitiveRoot ζ 420 := vertex_prim (by decide)
def phase (s : Bool) := ζ^(if s then 105 else 0)

theorem true_phase : phase true = Complex.I := by
  change Complex.exp _ ^ 105 = _
  rw [← Complex.exp_nat_mul,show ((105 : ℕ) : ℂ) * (2*Real.pi*Complex.I/((420:ℕ):ℂ)) =
      Real.pi/2 * Complex.I by push_cast; ring,Complex.exp_pi_div_two_mul_I]

theorem split (h : Small x) (hx : x ∈ R 420) :
    ∃ s : Bool, ∃ z ∈ R 105, x = phase s * z := by
  rcases h.pure hx with l|⟨z,m,e⟩
  · exact ⟨false,x,l,by simp [phase]⟩
  exact ⟨true,z,m,by rw [true_phase,e]⟩

theorem normal {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (cop : m.Coprime p)
    {w : ℂ} (hw : IsPrimitiveRoot w p) (hx : x ∈ R (m*p)) :
    ∃ a : Fin p → ℂ, (∀ i, a i ∈ R m) ∧ (∀ i : Fin p, i.val = 0 → a i = 0) ∧ x = eval w a := by
  obtain ⟨a,ha,e⟩ := expand hm hp.pos (hw.pow_of_coprime _ cop) hx
  let z : Fin p := ⟨0,hp.pos⟩
  exact ⟨fun i => a i-a z,fun i => sub_mem (ha i) (ha z),
    fun i hi => sub_eq_zero.mpr (congrArg a (Fin.ext hi)),e.trans (shift hp hw _ _)⟩

theorem five (hx : x ∈ R 5) : ∃ a : Fin 4 → ℤ,
    x = ∑ j : Fin 4, (ζ^84)^(j.val+1) * (a j : ℂ) := by
  have prim5 : IsPrimitiveRoot (ζ^84) 5 := prim.pow (by decide) (by decide)
  obtain ⟨b,m,z,e⟩ := normal (by decide : 0 < 1) (by decide) (by decide) prim5 hx
  obtain ⟨A⟩ := sample (by decide : 0 < 1)
  choose a ha using fun i => (A.mass_one_conductor (m i)).imp fun _ h => h.1
  refine ⟨fun j => a j.succ,?_⟩
  rw [e,eval,Fin.sum_univ_succ,z _ rfl,mul_zero,zero_add]
  exact sum_congr rfl fun j _ => by rw [ha]; rfl

theorem fifteen (hx : x ∈ R 15) : ∃ a : Fin 2 → Fin 4 → ℤ,
    x = ∑ i : Fin 2, (ζ^140)^(i.val+1) * ∑ j : Fin 4, (ζ^84)^(j.val+1) * (a i j : ℂ) := by
  have prim3 : IsPrimitiveRoot (ζ^140) 3 := prim.pow (by decide) (by decide)
  obtain ⟨b,m,z,e⟩ := normal (by decide : 0 < 5) (by decide) (by decide) prim3 hx
  choose a ha using fun i => five (m i)
  refine ⟨fun i => a i.succ,?_⟩
  rw [e,eval,Fin.sum_univ_succ,z _ rfl,mul_zero,zero_add]
  exact sum_congr rfl fun j _ => by rw [ha]; rfl

def seventh := ζ^60
theorem prim7 : IsPrimitiveRoot seventh 7 := prim.pow (by decide) (by decide)

private theorem match_seven (a : Fin 7 → ℂ) (z : a 0 = 0)
    (real : ∀ k < 7, k ≠ 0 → conj (eval (seventh^k) a) = eval (seventh^k) a)
    (i j : Fin 7) (h : i.val + j.val = 7) : conj (a i) = a j := by
  let u (l : Fin 7) := seventh ^ l.val
  have root (l) : u l ^7 = 1 := by unfold u; rw [pow_right_comm,prim7.pow_eq_one,one_pow]
  have inj : Function.Injective u := fun i j h => Fin.ext (prim7.pow_inj i.isLt j.isLt h)
  have rk (k : ℕ) (hk : k < 7) (ne : k ≠ 0) :
      conj (wave univ u a k) = wave univ u a k := by
    have e : wave univ u a k = eval (seventh^k) a :=
      sum_congr rfl fun i _ => by unfold u; rw [pow_right_comm]
    rw [e,real k hk ne]
  have sum := extract (s := univ) (b := a) (by decide) root (root 0)
  rw [coeff_self inj (mem_univ _),z,mul_zero] at sum
  have one : u 0 = 1 := by simp [u]
  simp only [one,one_pow,div_one] at sum
  have r (k) (hk : k < 7) : conj (wave univ u a k) = wave univ u a k := by
    by_cases ne : k = 0
    · subst k
      rw [← add_sum_erase _ _ (mem_range.mpr (by decide : 0 < 7)),add_eq_zero_iff_eq_neg] at sum
      rw [sum,map_neg,map_sum]
      exact congrArg Neg.neg (sum_congr rfl fun k hk => rk k
        (mem_range.mp (mem_of_mem_erase hk)) (mem_erase.mp hk).1)
    exact rk _ hk ne
  have eq := real_coeff (s := univ) (b := a) (by decide) root inj
    (fun k hk _ => r k hk) (by omega) (root j)
  have ci : Function.Injective (conj ∘ u) := Complex.conjAe.injective.comp inj
  have e : (conj ∘ u) i = u j := by
    have norm := Complex.norm_eq_one_of_pow_eq_one (root i) (by decide)
    rw [Function.comp_apply,← Complex.inv_eq_conj norm]
    exact (eq_inv_of_mul_eq_one_right (show u i*u j = 1 by
      unfold u; rw [← pow_add,h,prim7.pow_eq_one])).symm
  rw [coeff_self inj (mem_univ j),← e,coeff_self ci (mem_univ i)] at eq
  exact eq


def tracePair (x : ℂ) := x + conj x

theorem seven (h : Small x) (hx : x ∈ R 420) {s : Bool} {z : ℂ} (mz : z ∈ R 105)
    (e : x = phase s * z) : ∃ a : Fin 3 → ℂ, (∀ i, a i ∈ R 15) ∧
      x = ∑ i, tracePair (seventh^(i.val+1) * (phase s * a i)) := by
  obtain ⟨b,mb,b0,eq⟩ := normal (by decide : 0 < 15) (by decide) (by decide) prim7 mz
  let c (i : Fin 7) := phase s * b i
  have mem (i) : c i ∈ R 60 := by
    refine mul_mem (root_mem ?_) (ring_mono (by decide : 15 ∣ 60) (mb i))
    cases s
    · simp [phase]
    rw [true_phase,show 60 = 4*15 by decide,pow_mul,Complex.isPrimitiveRoot_I.pow_eq_one,one_pow]
  have l : x = eval seventh c := by
    rw [e,eq,eval,eval,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have real (k) (hk : k < 7) (ne : k ≠ 0) : conj (eval (seventh^k) c) = eval (seventh^k) c := by
    obtain ⟨σ,r⟩ := fresh_cover (by decide : 0 < 60) (by decide) (by decide) prim7 mem l k hk ne
    rw [← r,conj_comm (by decide) hx,h.real]
  have zero : c 0 = 0 := by simp [c,b0 0 rfl]
  have pair (i j : Fin 7) (sum : i.val+j.val = 7) :
      conj (seventh^i.val*c i) = seventh^j.val*c j := by
    rw [map_mul,match_seven c zero real i j sum,
      ← Complex.inv_eq_conj (by rw [norm_pow,
        Complex.norm_eq_one_of_pow_eq_one prim7.pow_eq_one (by decide),one_pow])]
    exact congrArg (· * c j) (eq_inv_of_mul_eq_one_right
      (by rw [← pow_add,sum,prim7.pow_eq_one])).symm
  let f (i : Fin 3) : Fin 7 := ⟨i.val+1,by omega⟩
  let d (i : Fin 7) := seventh^i.val*c i
  refine ⟨fun i => b (f i),fun i => mb (f i),?_⟩
  change x = ∑ i : Fin 3, tracePair (d (f i))
  rw [l,Fin.sum_univ_three]
  change ∑ i : Fin 7, d i = tracePair (d 1) + tracePair (d 2) + tracePair (d 3)
  have p (i j : Fin 7) (ij : i.val+j.val = 7) : tracePair (d i) = d i + d j :=
    congrArg (d i + ·) (pair i j ij)
  rw [p 1 6 rfl,p 2 5 rfl,p 3 4 rfl]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change d 0 + (d 1 + (d 2 + (d 3 + (d 4 + (d 5 + d 6))))) = _
  rw [show d 0 = 0 by simp [d,zero]]
  ring

abbrev Index := Fin 24
def splitIndex : Index ≃ Fin 3 × Fin 2 × Fin 4 :=
  (finProdFinEquiv (m := 3) (n := 8)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := 2) (n := 4)).symm)

def expIndex (s : Bool) (i : Index) :=
  60*((splitIndex i).1.val+1) + (if s then 105 else 0) +
  140*((splitIndex i).2.1.val+1) + 84*((splitIndex i).2.2.val+1)

def value (s : Bool) (a : Index → ℤ) :=
  ∑ i, (a i : ℂ) * tracePair (ζ^expIndex s i)

theorem coordinates (h : Small x) (hx : x ∈ R 420) : ∃ s a, x = value s a := by
  obtain ⟨s,z,mz,e⟩ := split h hx
  obtain ⟨b,mb,eq⟩ := seven h hx mz e
  choose a ha using fun i => fifteen (mb i)
  refine ⟨s,fun i => a (splitIndex i).1 (splitIndex i).2.1 (splitIndex i).2.2,?_⟩
  rw [eq,value,← splitIndex.symm.sum_comp]
  simp only [expIndex,Equiv.apply_symm_apply,Fintype.sum_prod_type]
  simp only [ha,mul_sum,tracePair,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [phase,seventh,pow_add,pow_mul,map_mul,map_pow,map_intCast]
  ring

end CatLib.CyclotomicMean.Lattice
