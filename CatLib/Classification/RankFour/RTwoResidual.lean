/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:21:02 +08:00
-/
module

public import CatLib.Classification.RankFour.RTwoSpectrum
public import CatLib.NumberTheory.InvolutionMoment
public import CatLib.Classification.RankFour.RTwoHighTwists

/-! # The eighteen residual twists for R₂ -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RTwo
open scoped Classical

/-- Repeating a twist with its natural multiplicity preserves all power
sums and produces exactly the prescribed number of roots. -/
private theorem repeat_roots {I : Type*} [DecidableEq I] (H : Finset I)
    (w : I → ℕ) (z : I → ℂ) (tz : ∀ i,IsOfFinOrder (z i)) (size : ∑ i∈H,w i=18) :
    ∃ ξ : Fin 18 → ℂ,(∀ i,IsOfFinOrder (ξ i)) ∧ ∀ k,
      ∑ i,ξ i^k=∑ i∈H,(w i:ℂ)*z i^k := by
  let T := (i : ↥H) × Fin (w i)
  have card : Fintype.card T=18 := by
    dsimp [T]; rw [Fintype.card_sigma]; simpa only [Fintype.card_fin,←Finset.sum_subtype H (fun _ => Iff.rfl)] using size
  let e : Fin 18 ≃ T := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => z (e i).1,fun i => tz _,fun k => ?_⟩
  rw [e.sum_comp (fun j : T => z j.1^k)]
  dsimp [T]; rw [Fintype.sum_sigma]
  simp
  exact Finset.sum_attach H (fun i => (w i:ℂ)*z i^k)

/-- After the low rows are removed, the residual Gram identities isolate
two nonzero differences and eighteen scalar twists. The first and second
indicators of X determine the two power sums. -/
theorem residual_roots {I : Type*} [DecidableEq I] (H : Finset I)
    (b : I → ℕ) (u : I → ℤ) (z : I → ℂ) (tor : ∀ i,IsOfFinOrder (z i)) (ε : ℤ)
    (non : ∀ i∈H,u i≠0 → 0<b i)
    (b2 : ∑ i∈H,(b i:ℤ)^2=26) (bu : ∑ i∈H,(b i:ℤ)*u i=4)
    (u2 : ∑ i∈H,(u i)^2=2)
    (diff : ∑ i∈H,(u i:ℂ)*(3*b i*(δ:ℂ)+2*u i)*z i= -(6*(δ:ℂ)+2))
    (one : (8+30*(δ:ℂ))+(∑ i∈H,((b i:ℂ)-u i)*(3*b i*(δ:ℂ)+2*u i)*z i)=0)
    (two : (8+30*(δ:ℂ))+(∑ i∈H,((b i:ℂ)-u i)*(3*b i*(δ:ℂ)+2*u i)*z i^2)=ε*(3+3*(δ:ℂ)^2))
    :
    ∃ ξ : Fin 18→ℂ,(∀ i,IsOfFinOrder (ξ i)) ∧
      ∑ i,ξ i= -2-2*(Real.sqrt 10:ℂ) ∧
      ∃ t : ℤ, ∑ i,ξ i^2= -2+(t:ℂ)*(Real.sqrt 10:ℂ) := by
  classical
  have nu : ∑ i∈H,(u i).natAbs^2=2 := by
    exact_mod_cast (by simpa only [Int.natCast_natAbs,sq_abs] using u2 :
      ∑ i∈H,((u i).natAbs:ℤ)^2=2)
  obtain ⟨j,hj,k,hk,ne,sj,sk,zero⟩ := two_rows_of_sum_square_two H (fun i => (u i).natAbs) nu
  let K := (H.erase j).erase k
  have hk' : k∈H.erase j := Finset.mem_erase.mpr ⟨ne.symm,hk⟩
  have split {M : Type} [AddCommMonoid M] (f : I → M) :
      ∑ i∈H,f i=(∑ i∈K,f i)+f j+f k := by
    rw [←Finset.add_sum_erase H f hj,←Finset.add_sum_erase (H.erase j) f hk']; dsimp only [K]; ac_rfl
  have null (i) (hi : i∈K) : u i=0 := by
    obtain ⟨ik,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨ij,hi⟩ := Finset.mem_erase.mp hi
    exact Int.natAbs_eq_zero.mp (zero i hi ij ik)
  have sign (i) (s : (u i).natAbs=1) : u i=1 ∨ u i= -1 := by
    have h : |u i|=1 := by simpa only [Int.natCast_natAbs,Int.natCast_one] using congrArg ((↑):ℕ→ℤ) s
    exact sq_eq_one_iff.mp (by rw [←sq_abs,h];norm_num)
  have lo (i) (hi : i∈H) (si : (u i).natAbs=1) := non i hi (fun h => by simp [h] at si)
  rw [split (fun i => (b i:ℤ)*u i)] at bu
  rw [split (fun i => (b i:ℤ)^2)] at b2
  rw [split (fun i => (u i:ℂ)*(3*b i*(δ:ℂ)+2*u i)*z i)] at diff
  have bk : 0≤∑ i∈K,(b i:ℤ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bb : (b j)^2+(b k)^2≤26 := by exact_mod_cast (by linarith only [bk,b2] : (b j:ℤ)^2+(b k:ℤ)^2≤26)
  have sumZero (f : I → ℂ) : ∑ i∈K,(u i:ℂ)*f i=0 := Finset.sum_eq_zero fun i hi => by simp [null i hi]
  have bu' : (b j:ℤ)*u j+(b k:ℤ)*u k=4 := by
    have h : (∑ i∈K,(b i:ℤ)*u i)=0 := Finset.sum_eq_zero fun i hi => by rw [null i hi,mul_zero]
    simpa only [h,zero_add] using bu
  have diff' : (u j:ℂ)*(3*b j*(δ:ℂ)+2*u j)*z j+(u k:ℂ)*(3*b k*(δ:ℂ)+2*u k)*z k= -(6*(δ:ℂ)+2) := by
    simpa only [mul_assoc,sumZero,zero_add] using diff
  obtain ⟨uj,uk,bj,bk',z1,z2⟩ := high_twists δ (by linarith only [delta_gt]) (by linarith only [sq]) (b j) (b k) (u j) (u k) (z j) (z k)
    (sign j sj) (sign k sk) (lo j hj sj) (lo k hk sk) bb (by simpa [mul_comm] using bu') (tor j) (tor k) diff'
  have N : ∑ i∈K,(b i)^2=18 := by
    rw [bj,bk'] at b2
    norm_num at b2
    exact_mod_cast (by linarith only [b2] : ∑ i∈K,(b i:ℤ)^2=18)
  let S (t : ℕ) := ∑ i∈K,(b i:ℂ)^2*(z i)^t
  have collapse (t : ℕ) :
      (∑ i∈H,((b i:ℂ)-u i)*(3*b i*(δ:ℂ)+2*u i)*(z i)^t) =
      3*(δ:ℂ)*S t+(6*(δ:ℂ)+2)*((z j)^t+(z k)^t) := by
    rw [split (fun i => ((b i:ℂ)-u i)*(3*b i*(δ:ℂ)+2*u i)*(z i)^t)]
    have h : (∑ i∈K,((b i:ℂ)-u i)*(3*b i*(δ:ℂ)+2*u i)*(z i)^t)=3*(δ:ℂ)*S t := by
      dsimp only [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [null i hi]; push_cast; ring
    rw [h,uj,uk,bj,bk']; push_cast;ring
  have c1 := collapse 1
  simp only [pow_one,z1] at c1
  rw [c1] at one
  rw [collapse,z2] at two
  let v := (Real.sqrt 10:ℂ)
  have sqv : v^2=10 := by dsimp only [v]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
  have dv : (δ:ℂ)=3+v := by simp [δ,v]
  have ds : (δ:ℂ)^2=1+6*(δ:ℂ) := by exact_mod_cast sq
  have nzd : 3*(δ:ℂ)≠0 := mul_ne_zero (by norm_num) (by exact_mod_cast (show δ≠0 by linarith only [delta_gt]))
  have fst : S 1= -2-2*v := by
    apply mul_left_cancel₀ nzd
    rw [dv] at one ⊢
    linear_combination one+6*sqv
  have snd : S 2= -2+((2*ε-2:ℤ):ℂ)*v := by
    apply mul_left_cancel₀ nzd
    rw [ds,dv] at two
    rw [dv]
    push_cast
    linear_combination two+(6-6*(ε:ℂ))*sqv
  obtain ⟨ξ,torξ,powers⟩ := repeat_roots K (fun i => (b i)^2) z tor N
  refine ⟨ξ,torξ,?_,2*ε-2,?_⟩
  · simpa [S] using (powers 1).trans (by simpa [S] using fst)
  · simpa [S] using (powers 2).trans (by simpa [S] using snd)

end CatLib.RankFour.RTwo
