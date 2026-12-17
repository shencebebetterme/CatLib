/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:27:53 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairObstructionData
public import CatLib.Classification.RankFour.DualPairQuadraticExclusion

/-! # Norm and trace bounds for the two quadratic pairs -/
@[expose] public section
noncomputable section
open IntermediateField
namespace CatLib.RankFour.DualPairQuadraticWitness
variable (Q : DualPairQuadraticWitness)

/-- The larger signed codegree is used in the comparison. -/
structure Chosen where
  r : Q.S.RealRow
  ordered : (r.gal Q.σ).mass ≤ r.mass
  v_mem : (r.v:ℂ) ∈ Q.L
  w_mem : (r.w:ℂ) ∈ Q.L
  nv : r.v ≠ 0
  nw : r.w ≠ 0
  iv : IsIntegral ℤ (r.v:ℂ)
  iw : IsIntegral ℤ (r.w:ℂ)
  moved : r.v ≠ (r.gal Q.σ).v ∨ r.w ≠ (r.gal Q.σ).w
  quotient : IsIntegral ℤ ((r.mass:ℂ)/(Q.o.mass:ℂ))
  repeated : IsIntegral ℤ ((r.mass:ℂ)/(Q.S.g:ℂ))

theorem exists_chosen : Nonempty Q.Chosen := by
  obtain ⟨r,o,vm,wm,nv,nw,iv,iw,m,q,g⟩ := Q.oriented
  exact ⟨⟨r,o,vm,wm,nv,nw,iv,iw,m,q,g⟩⟩

namespace Chosen
variable {Q} (B : Q.Chosen)

abbrev D := Q.o.mass
abbrev D' := (Q.o.gal Q.σ).mass
abbrev E := B.r.mass
abbrev E' := (B.r.gal Q.σ).mass
abbrev ratio := B.E' / D' (Q := Q)

theorem dpos : 1 < D (Q := Q) := Q.o.one_lt_mass Q.ordinaryPositive.1.ne'
theorem dpos' : 1 < D' (Q := Q) := (Q.o.gal Q.σ).one_lt_mass (by
  intro hv
  have eq := Q.o.gal_v Q.σ
  rw [hv,Complex.ofReal_zero] at eq
  exact (_root_.map_ne_zero Q.σ).mpr (by exact_mod_cast Q.ordinaryPositive.1.ne') eq.symm)
theorem epos : 1 < B.E := B.r.one_lt_mass B.nv
theorem epos' : 1 < B.E' := (B.r.gal Q.σ).one_lt_mass (by
  intro hv
  have eq := B.r.gal_v Q.σ
  rw [hv,Complex.ofReal_zero] at eq
  exact (_root_.map_ne_zero Q.σ).mpr (by exact_mod_cast B.nv) eq.symm)
theorem e_mem : (B.E:ℂ) ∈ Q.L := B.r.mass_mem Q.L B.v_mem B.w_mem

theorem ratio_conj : (B.ratio:ℂ)=Q.σ ((B.E:ℂ)/(Q.o.mass:ℂ)) := by
  simp [ratio, E', D',PairForm.RealRow.gal_mass]
theorem ratio_mem : (B.ratio:ℂ) ∈ Q.L := B.ratio_conj ▸ Q.conjugate_mem (Q.L.div_mem B.e_mem Q.D_mem)
theorem ratio_integral : IsIntegral ℤ (B.ratio:ℂ) := B.ratio_conj ▸ B.quotient.map Q.σ.toRingHom.toIntAlgHom
theorem ratio_gal : Q.σ (B.ratio:ℂ)=(B.E:ℂ)/(Q.o.mass:ℂ) := by
  rw [B.ratio_conj,Q.conjugate_twice (Q.L.div_mem B.e_mem Q.D_mem)]

/-- The norm of the quotient, trace of its conjugate, and unsigned trace
and norm, together with their positivity and the numerical consequences of Lemma 4.3. -/
structure Bounds where
  k : ℤ
  z : ℤ
  n : ℤ
  dtrace : ℤ
  norm : B.E*B.E' = (k:ℝ)*(Q.o.mass*(Q.o.gal Q.σ).mass)
  trace : (z:ℝ) = B.ratio+(k:ℝ)/B.ratio
  normD : (n:ℝ)=Q.o.mass*(Q.o.gal Q.σ).mass
  traceD : (dtrace:ℝ)=Q.o.mass+(Q.o.gal Q.σ).mass
  k_cases : k=1 ∨ k=2
  g_cases : Q.S.g=3 ∨ Q.S.g=4
  only_three : k=2 → Q.S.g=3
  lower : (k:ℝ) < B.ratio
  upper : B.ratio < B.E'
  recip : dtrace*Q.O.g = n*(Q.O.g-2)
  ratio_norm : B.ratio*(B.E/Q.o.mass) = k

theorem bounds : Nonempty B.Bounds := by
  let D := Q.o.mass
  let D' := (Q.o.gal Q.σ).mass
  let E := B.E
  let E' := B.E'
  let s := B.ratio
  have pd : 1<D := dpos (Q := Q)
  have pd' : 1<D' := dpos' (Q := Q)
  have pe : 1<E := B.epos
  have pe' : 1<E' := B.epos'
  have pd0 : 0<D := by linarith
  have pd0' : 0<D' := by linarith
  have pe0 : 0<E := by linarith
  have pe0' : 0<E' := by linarith
  have smaller : E < D := Q.strict B.r
  have simple : s=E'/D' := rfl
  have ps : 0<s := div_pos pe0' pd0'
  have sgal : Q.σ (s:ℂ)=((E/D:ℝ):ℂ) :=
    B.ratio_gal.trans (Complex.ofReal_div E D).symm
  obtain ⟨z,k,trace,norm⟩ := Q.integers B.ratio_mem B.ratio_integral sgal
  change (z:ℝ)=s+E/D at trace
  change (k:ℝ)=s*(E/D) at norm
  have kp : 0 < (k:ℝ) := norm ▸ mul_pos ps (div_pos pe0 pd0)
  have ki : 0 < k := by exact_mod_cast kp
  have prod : E*E'=(k:ℝ)*(D*D') := by
    rw [norm,simple]
    field_simp [pd0.ne',pd0'.ne']
  have sr : (k:ℝ)/s=E/D := by rw [norm,mul_comm]; exact mul_div_cancel_right₀ _ ps.ne'
  have tr : (z:ℝ)=s+(k:ℝ)/s := by rwa [sr]
  have low : (k:ℝ)<s := by
    rw [norm]
    exact mul_lt_of_lt_one_right ps ((div_lt_one pd0).mpr smaller)
  have high : s<E' := div_lt_self pe0' pd'
  have oo := Q.o.moved_coordinates Q.L Q.σ Q.ordinaryField Q.D_mem Q.moved
  have oc := Q.o.reciprocal (Q.o.gal Q.σ) oo
  have sc := B.r.reciprocal (B.r.gal Q.σ) B.moved
  change 1/D+1/D'+2/(Q.O.g:ℝ)=1 at oc
  change 1/E+1/E'+2/(Q.S.g:ℝ)=1 at sc
  have ut (one : k=1) : 3 ≤ D/E+E/D := by
    have h1 : 1 < s := by simpa [one] using low
    have val : s = D/E := by
      have n : (1:ℝ) = s*(E/D) := by simpa [one] using norm
      field_simp at n ⊢
      linarith only [n]
    have zz : (2:ℝ)<z := by
      rw [trace,← one_div_div D E,←val]
      have sq := sq_pos_of_pos (sub_pos.mpr h1)
      apply lt_of_mul_lt_mul_right _ ps.le
      field_simp
      nlinarith only [sq]
    have zz' : (2:ℤ)<z := by exact_mod_cast zz
    have ge : 3 ≤ z := by omega
    rw [←val, ←trace]
    exact_mod_cast ge
  let F := Q.O.g.toNat
  let G := Q.S.g.toNat
  let K := k.toNat
  have hF : (F:ℤ)=Q.O.g := Int.toNat_of_nonneg (by have := Q.O.g_ge;omega)
  have hG : (G:ℤ)=Q.S.g := Int.toNat_of_nonneg (by have := Q.S.g_ge;omega)
  have hK : (K:ℤ)=k := Int.toNat_of_nonneg ki.le
  have F' : (F:ℝ)=(Q.O.g:ℝ) := by exact_mod_cast hF
  have G' : (G:ℝ)=(Q.S.g:ℝ) := by exact_mod_cast hG
  have K' : (K:ℝ)=(k:ℝ) := by exact_mod_cast hK
  have bound := dualPair_codegree_bounds D D' E E' K F G Q.rankBound pd' pe' B.ordered smaller
    (by omega) (by have := Q.O.g_ge;omega) (by have := Q.S.g_ge;omega) (F' ▸ Q.codegreeBound)
    (K' ▸ prod) (by rw [F'];linarith only [oc]) (by rw [G'];linarith only [sc])
    (fun h => ut (by omega)) (Q.S.e-Q.S.f) (Q.S.c-Q.S.d) hG (pairCodegree_parity Q.S.associative)
  obtain ⟨t,n,traceD,normD⟩ := Q.integers Q.D_mem Q.integralD (Q.o.gal_mass Q.σ).symm
  have reciproc : t*Q.O.g=n*(Q.O.g-2) := by
    have nz : (Q.O.g:ℝ) ≠ 0 := by exact_mod_cast (show Q.O.g ≠ 0 by have := Q.O.g_ge;omega)
    have eq := oc
    field_simp [pd0.ne',pd0'.ne',nz] at eq
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [traceD,normD]
    change (D+D')* _= (D*D')*_
    linear_combination eq
  exact ⟨⟨k,z,n,t,prod,tr,normD,traceD,by omega,by omega,by intros;omega,low,high,reciproc,norm.symm⟩⟩

end Chosen
end CatLib.RankFour.DualPairQuadraticWitness
