module

public import CatLib.Classification.RankFour.QuadraticOrbitArithmetic
public import papers.Rank4.QuadraticConductorProfiles
public import Mathlib.Data.Nat.Squarefree

/-! # Integral coordinates for the two real embeddings in §3.4 -/

@[expose] public section
noncomputable section
namespace Papers.Rank4.QuadraticConductor
open CatLib CatLib.RankFour IntermediateField

/-- The positive fundamental discriminant for the squarefree radicand. -/
def fundamentalDiscriminant (m : ℕ) : ℕ := if m % 4 = 1 then m else 4*m

theorem fundamentalDiscriminant_range {m : ℕ} (large : 1<m) (sf : Squarefree m) :
    DiscriminantRange (fundamentalDiscriminant m) := by
  have ns : ¬4∣m := fun h => (Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two) h
  unfold fundamentalDiscriminant DiscriminantRange
  split_ifs with odd
  · by_cases nine : m=9
    · subst m
      exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp sf 3 (by decide)) (by decide))
    · omega
  · omega

/-- An integral real quadratic element has doubled coordinates (a,b) with
a ≡ bc mod 2, for the fundamental discriminant c. -/
structure IntegerCoordinates (c : ℕ) (x y : ℂ) where
  trace : ℤ
  coeff : ℤ
  sum : (trace:ℂ)=x+y
  difference : x-y=(coeff:ℂ)*(Real.sqrt c:ℂ)
  parity : trace%2=(coeff*c)%2

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {τ : ℂ ≃+* ℂ}
  (pair : ∀ x : K,((Algebra.trace ℚ K x:ℚ):ℂ)=(x:ℂ)+τ x ∧
    ((Algebra.norm ℚ x:ℚ):ℂ)=(x:ℂ)*τ x)

include pair

/-- The difference of conjugates is an integer multiple of √m. This uses
squarefreeness to remove the apparent denominator m. -/
private theorem integral_difference {m : ℕ} (sf : Squarefree m)
    {r : ℂ} (rm : r∈K) (rs : r^2=(m:ℂ)) (rn : r≠0) (anti : τ r= -r)
    {x : ℂ} (xm : x∈K) (xi : IsIntegral ℤ x) :
    ∃ b : ℤ, x-τ x=(b:ℂ)*r := by
  let v := x-τ x
  have vm : v∈K := K.sub_mem xm (trace_conjugate pair xm).1
  have vi : IsIntegral ℤ v := xi.sub (xi.map τ.toRingHom.toIntAlgHom)
  have vc : τ v= -v := by simp only [v,map_sub,(trace_conjugate pair xm).2];ring
  have ri : IsIntegral ℤ r := (rs ▸ (isIntegral_natCast m) : IsIntegral ℤ (r^2)).of_pow (by decide : 0<2)
  obtain ⟨h,hh⟩ := quadratic_fixed_integer pair (K.mul_mem vm rm) (vi.mul ri)
    (by rw [map_mul,vc,anti,neg_mul_neg])
  obtain ⟨j,hj⟩ := quadratic_fixed_integer pair (x:=v^(2:ℕ)) (K.toSubalgebra.pow_mem vm 2) (vi.pow 2)
    (by rw [map_pow,vc,neg_sq])
  have sq : h^2=(m:ℤ)*j := by
    exact_mod_cast (show (h:ℂ)^2=(m:ℂ)*j by rw [hh,hj,mul_pow,rs];ring)
  obtain ⟨b,hb⟩ := ((Int.squarefree_natCast.mpr sf).dvd_pow_iff_dvd two_ne_zero).mp
    (show (m:ℤ)∣h^2 from ⟨j,sq⟩)
  refine ⟨b,mul_right_cancel₀ rn ?_⟩
  change v*r=(b:ℂ)*r*r
  rw [←hh,hb,Int.cast_mul,mul_assoc,←pow_two,rs]
  push_cast
  ring

/-- Every integral element of a real quadratic field has discriminant
coordinates, including integers fixed by the nontrivial embedding. -/
theorem integerCoordinates {m : ℕ} (sf : Squarefree m) (large : 1<m)
    (rm : (Real.sqrt m:ℂ)∈K) (anti : τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    {x : ℂ} (xm : x∈K) (xi : IsIntegral ℤ x) :
    Nonempty (IntegerCoordinates (fundamentalDiscriminant m) x (τ x)) := by
  have sq : (Real.sqrt m:ℂ)^2=(m:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m)
  have rn : (Real.sqrt m:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (show (0:ℝ)<m by exact_mod_cast (by omega : 0<m))).ne'
  obtain ⟨b,db⟩ := integral_difference pair sf rm sq rn anti xm xi
  obtain ⟨a,n,hs,hp⟩ := RankThree.quadratic_trace_norm_integers K pair xm xi
  have discr : a^2=(m:ℤ)*b^2+4*n := by
    exact_mod_cast (show (a:ℂ)^2=(m:ℂ)*b^2+4*n by
      have dd := congrArg (·^2) db
      rw [mul_pow,sq] at dd
      rw [hs,hp];linear_combination dd)
  have four : ¬4∣m := fun h => (Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two) h
  have mm : (m:ℤ)%4=1 ∨ (m:ℤ)%4=2 ∨ (m:ℤ)%4=3 := by omega
  have residues (j : ℤ) : j^2%4=j%2 := by
    rw [pow_two,Int.mul_emod]
    have rem : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
    rcases rem with h|h|h|h <;> rw [h] <;> norm_num <;> omega
  have mod4 := congrArg (·%4) discr
  change a^2%4=((m:ℤ)*b^2+4*n)%4 at mod4
  rw [Int.add_emod,Int.mul_emod (m:ℤ),Int.mul_emod 4 n] at mod4
  simp only [residues] at mod4
  norm_num at mod4
  unfold fundamentalDiscriminant
  split_ifs with odd
  · refine ⟨⟨a,b,hs,db,?_⟩⟩
    rw [show (m:ℤ)%4=1 by omega] at mod4
    have rem : b%2=0 ∨ b%2=1 := by omega
    rcases rem with h|h <;> rw [h] at mod4 <;> norm_num at mod4 <;>
      rw [Int.mul_emod,h,show (m:ℤ)%2=1 by omega] <;> omega
  · have even : b%2=0 ∧ a%2=0 := by
      rcases mm with m1|m2|m3
      · omega
      · rw [m2] at mod4;omega
      · rw [m3] at mod4;omega
    have root : Real.sqrt (↑(4*m):ℝ)=2*Real.sqrt m := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    refine ⟨⟨a,b/2,hs,?_,?_⟩⟩
    · rw [db,root,Complex.ofReal_mul]
      have bv : ((b:ℂ))=2*((b/2:ℤ):ℂ) := by exact_mod_cast (show b=2*(b/2) by omega)
      push_cast
      linear_combination (Real.sqrt m:ℂ)*bv
    · rw [even.2]
      push_cast
      have d : (2:ℤ)∣b/2*(4*m) := ⟨b/2*(2*m),by ring⟩
      exact (Int.emod_eq_zero_of_dvd d).symm

/-- An irrational integral real element generates a squarefree radical:
its two conjugates differ by a positive integral multiple of that radical. -/
theorem exists_squarefree_radical {x y : ℝ} (ord : y<x)
    (xm : (x:ℂ)∈K) (xi : IsIntegral ℤ (x:ℂ)) (conj : τ (x:ℂ)=(y:ℂ))
    (irr : ¬∃ q : ℚ,(q:ℝ)=x) :
    ∃ m : ℕ, 1<m ∧ Squarefree m ∧
      (Real.sqrt m:ℂ)∈K ∧ τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ) := by
  obtain ⟨a,n,hs,hp⟩ := RankThree.quadratic_trace_norm_integers K pair xm xi
  rw [conj] at hs hp
  have hsr : (a:ℝ)=x+y := by exact_mod_cast hs
  have hnr : (n:ℝ)=x*y := by exact_mod_cast hp
  let t := a^2-4*n
  have h : (t:ℝ)=(x-y)^2 := by dsimp [t];push_cast;rw [hsr,hnr];ring
  have pos : 0<t := by exact_mod_cast (h ▸ sq_pos_of_pos (sub_pos.mpr ord) : (0:ℝ)<t)
  obtain ⟨m,b,mp,bp,delta,sf⟩ := Nat.sq_mul_squarefree_of_pos (show 0<t.toNat by omega)
  have rn : ((t.toNat:ℕ):ℝ)=t := by exact_mod_cast Int.toNat_of_nonneg pos.le
  have eq : ((b:ℝ)*Real.sqrt m)^2=(x-y)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg m),←h,←rn]
    exact_mod_cast delta
  have rd : (b:ℝ)*Real.sqrt m=x-y := (sq_eq_sq₀ (by positivity) (sub_pos.mpr ord).le).mp eq
  have large : 1<m := by
    by_contra! hn
    have one : m=1 := by omega
    rw [one,Nat.cast_one,Real.sqrt_one,mul_one] at rd
    exact irr ⟨(a+b:ℚ)/2,by push_cast;linarith only [rd,hsr]⟩
  have dc : (Real.sqrt m:ℂ)=((x:ℂ)-(y:ℂ))/b := by
    exact_mod_cast (show Real.sqrt m=(x-y)/b by apply (eq_div_iff (by positivity)).mpr;simpa [mul_comm] using rd)
  have ym := (trace_conjugate pair xm).1
  rw [conj] at ym
  refine ⟨m,large,sf,dc ▸ K.div_mem (K.sub_mem xm ym) (K.natCast_mem b),?_⟩
  have back := (trace_conjugate pair xm).2
  rw [conj] at back
  rw [dc,map_div₀,map_sub,map_natCast,conj,back]
  ring

end Papers.Rank4.QuadraticConductor
