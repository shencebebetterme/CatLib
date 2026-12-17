/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:53:12 +08:00
-/
module

public import CatLib.Classification.RankFour.ShortOrdinaryBounds

/-! # The unit-norm short ordinary branch of Theorem 7.12 -/

@[expose] public section
namespace CatLib.RankFour.ShortOrdinary

/-- A short ordinary pair and a long signed pair cannot occur above the
rank-four cutoff when the signed and ordinary dimension norms agree. -/
theorem dimension_exclusion (f g : Fin 4 → ℝ) (pf : ∀ i,0<f i) (pg : ∀ i,0<g i)
    (ordinaryMass : ∑ i,1/f i=1) (signedMass : ∑ i,1/g i=1)
    (large : 1000≤f 0) (coarse : f 0<8000) (dpos : 1<f 1)
    (order : g 1≤g 0) (smallE : g 0<f 0)
    {M T N B L H n z : ℕ} (ordTrace : (T:ℝ)=f 2+f 3) (ordProd : (M:ℝ)=f 2*f 3)
    (short : M<100) (sgnTrace : (H:ℝ)=g 2+g 3) (sgnProd : (L:ℝ)=g 2*g 3)
    (long : 100≤L) (normD : (N:ℝ)=f 0*f 1) (normE : (N:ℝ)=g 0*g 1)
    (traceE : (B:ℝ)=g 0+g 1) (traceD : (n:ℝ)=f 0/f 1+f 1/f 0)
    (traceU : (z:ℝ)=g 0/f 0+f 0/g 0) (zlo : 3≤z) (zhi : z≤53)
    (units : IsSquare ((n^2-4)*(z^2-4))) (divides : L∣N) (ostrik : L∣H^2)
    (joint : IsSquare ((H^2-4*L)*(z^2-4)))
    (moment : g 0*((∑ i,(1/f i)^2)+(∑ i,(1/g i)^2)-1)≤1+Real.sqrt (3*(g 0-1))) : False := by
  let p := 1/f 0+1/f 1
  let q := 1/g 0+1/g 1
  have mp : 0<(M:ℝ) := ordProd ▸ mul_pos (pf 2) (pf 3)
  have np : 0<(N:ℝ) := normD ▸ mul_pos (pf 0) (pf 1)
  have lp : 0<(L:ℝ) := sgnProd ▸ mul_pos (pg 2) (pg 3)
  have reciprocal (x : Fin 4 → ℝ) (pos : ∀ i,0<x i) (mass : ∑ i,1/x i=1) :
      1/x 0+1/x 1=1-(x 2+x 3)/(x 2*x 3) := by
    rw [Fin.sum_univ_four] at mass
    have id : (x 2+x 3)/(x 2*x 3)=1/x 2+1/x 3 := by
      field_simp [(pos 2).ne',(pos 3).ne']
      ring
    linarith only [mass,id]
  have pm : p=1-(T:ℝ)/M := by rw [ordTrace,ordProd]; exact reciprocal f pf ordinaryMass
  have qm : q=1-(H:ℝ)/L := by rw [sgnTrace,sgnProd]; exact reciprocal g pg signedMass
  have pn : p*(M:ℝ)=M-T := by rw [pm]; field_simp
  have qn : q*(N:ℝ)=B := by
    dsimp only [q]
    rw [normE,traceE]
    field_simp [(pg 0).ne',(pg 1).ne']
    ring
  have mpos : T<M := by
    have pp : 0<p := add_pos (one_div_pos.mpr (pf 0)) (one_div_pos.mpr (pf 1))
    exact_mod_cast (show (T:ℝ)<M by linarith only [pn,mul_pos pp mp])
  have B_le : B≤N := by
    have qlt : q≤1 := qm ▸ sub_le_self _ (div_nonneg (Nat.cast_nonneg _) lp.le)
    exact_mod_cast (show (B:ℝ)≤N by rw [←qn]; exact mul_le_of_le_one_left np.le qlt)
  have scaled : p*(f 0+f 1)=n+2 := by
    dsimp [p]
    rw [traceD]
    field_simp [(pf 0).ne',(pf 1).ne']
    ring
  have normP : (N:ℝ)*p^2=n+2 := by
    rw [normD,traceD]
    dsimp [p]
    field_simp [(pf 0).ne',(pf 1).ne']
    ring
  have ne : f 1<f 0 := by
    have prod := mul_lt_mul_of_pos_right smallE (pg 1)
    have h : f 0*f 1 < f 0*f 0 := by
      rw [←normD,normE]
      exact prod.trans_le (mul_le_mul_of_nonneg_left (order.trans smallE.le) (pf 0).le)
    exact (mul_lt_mul_iff_right₀ (pf 0)).mp h
  have nlo : 3≤n := by
    have gt : 2<f 0/f 1+f 1/f 0 := by
      field_simp [pf 0,pf 1]
      nlinarith only [sq_pos_of_pos (sub_pos.mpr ne)]
    exact_mod_cast (show (2:ℝ)<n by rwa [traceD])
  have nhi : n<8002 := by
    have a : f 0/f 1<f 0 := div_lt_self (pf 0) dpos
    have b := (div_lt_one (pf 0)).mpr ne
    exact_mod_cast (show (n:ℝ)<8002 by linarith only [a,b,coarse,traceD])
  have high : 1000*(M-T)≤M*(n+2) := by
    have h := mul_le_mul_of_nonneg_left (large.trans (le_add_of_nonneg_right (pf 1).le))
      (show 0≤p by dsimp [p]; positivity)
    have hr : (1000:ℝ)*((M:ℝ)-T)≤M*((n:ℝ)+2) := by
      rw [←pn,←scaled]
      linarith only [mul_le_mul_of_nonneg_right h mp.le]
    exact_mod_cast (by simpa only [Nat.cast_sub mpos.le] using hr : (1000:ℝ)*(↑(M-T):ℝ)≤M*((n:ℝ)+2))
  have nn : N*(M-T)^2=M^2*(n+2) := by
    exact_mod_cast (show (N:ℝ)*(↑(M-T):ℝ)^2=(M:ℝ)^2*((n:ℝ)+2) by
      rw [Nat.cast_sub mpos.le,←pn,←normP]
      ring)
  have reflect := reconstruct_trace (pf 1) ne.le smallE (pg 0) (normD.symm.trans normE)
    traceD traceU units
  have root_le : unitRadical n z≤(n+2)*z := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [reflect,mul_nonneg (show 0≤2*(1/f 0+1/f 1) by positivity)
      (add_nonneg (pg 0).le (pg 1).le)]
  have bb : B*(2*(M-T))=M*((n+2)*z-unitRadical n z) := by
    exact_mod_cast (show (B:ℝ)*(2*(↑(M-T):ℝ))=(M:ℝ)*(↑((n+2)*z-unitRadical n z):ℝ) by
      rw [Nat.cast_sub mpos.le,Nat.cast_sub root_le]
      push_cast
      rw [←pn,traceE]
      linear_combination (M:ℝ)*reflect)
  have sh : H*N=(N-B)*L := by
    have qh : q*(L:ℝ)=L-H := by rw [qm]; field_simp
    exact_mod_cast (show (H:ℝ)*N=(↑(N-B):ℝ)*L by
      rw [Nat.cast_sub B_le,←qn]
      linear_combination (N:ℝ)*qh)
  have disc {x y : ℝ} {a b : ℕ} (sum : (a:ℝ)=x+y) (prod : (b:ℝ)=x*y) : 4*b≤a^2 := by
    exact_mod_cast (show (4:ℝ)*b≤(a:ℝ)^2 by rw [sum,prod]; nlinarith only [sq_nonneg (x-y)])
  let u := (∑ i,(1/f i)^2)+(∑ i,(1/g i)^2)-1
  have pairMom (x : Fin 4 → ℝ) (pos : ∀ i,0<x i) (mass : ∑ i,1/x i=1) :
      (∑ i,(1/x i)^2)=(1/x 0+1/x 1)^2+(1-(1/x 0+1/x 1))^2-2/(x 0*x 1)-2/(x 2*x 3) := by
    rw [Fin.sum_univ_four] at mass ⊢
    rw [show 1-(1/x 0+1/x 1)=1/x 2+1/x 3 by linarith only [mass]]
    ring
  have exactU : (excess M T N B L:ℝ)=u := by
    dsimp [excess,u]
    push_cast
    rw [pairMom f pf ordinaryMass,pairMom g pg signedMass]
    change _=p^2+(1-p)^2-2/(f 0*f 1)-2/(f 2*f 3)+(q^2+(1-q)^2-2/(g 0*g 1)-2/(g 2*g 3))-1
    rw [←normD,←normE,←ordProd,←sgnProd,←pn,←qn,mul_div_cancel_right₀ _ mp.ne',mul_div_cancel_right₀ _ np.ne']
    ring
  have preliminary : (excess M T N B 100:ℝ)≤u := by
    rw [←exactU]
    dsimp [excess]
    push_cast
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<100)
      (show (100:ℝ)≤L by exact_mod_cast long)
    linarith only [h]
  exact exclude short (by exact_mod_cast (show (0:ℝ)<T by rw [ordTrace]; exact add_pos (pf 2) (pf 3)))
    mpos (disc ordTrace ordProd) nlo nhi zlo (by omega) units high nn bb (disc traceE normE)
    (possibleMoment_of_bound (pg 1) order normE traceE preliminary moment) long
    (Nat.le_of_dvd (by exact_mod_cast np) divides) divides sh (disc sgnTrace sgnProd) ostrik joint
    (possibleMoment_of_bound (pg 1) order normE traceE exactU.le moment)

end CatLib.RankFour.ShortOrdinary
