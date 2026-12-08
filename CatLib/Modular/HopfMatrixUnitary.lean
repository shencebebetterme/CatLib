module

public import CatLib.Modular.FlatSpectrum
public import CatLib.FusionRing.CharacterCompleteness
public import CatLib.FusionRing.CharacterOrthogonality

/-! # Unitarity of Hopf-link matrices from balancing and the Gauss sum -/
@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open Matrix
open scoped Classical ComplexConjugate
variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A]

/-- The regular character matrix, normalized by the square roots of its
formal codegrees, is unitary. -/
private theorem normalizedCharacters (B : BasedRingData I A) (χ : I → A →+* ℂ)
    (distinct : Function.Injective χ) (dual : ∀ a i,χ a (B.basis (B.dual i))=star (χ a (B.basis i)))
    (e : I) (one : B.basis e=1) :
    ∃ w : I → ℝ, (∀ i,0<w i) ∧
      let U := Matrix.of (fun i j => (w i:ℂ)*χ i (B.basis j))
      Uᴴ*U=1 := by
  let n (a : I) := ∑ i,‖χ a (B.basis i)‖^2
  have pos (a) : 0<n a := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨e,Finset.mem_univ _,by simp [one]⟩
  let w (a) := (Real.sqrt (n a))⁻¹
  have wp a : 0<w a := inv_pos.mpr (Real.sqrt_pos.mpr (pos a))
  refine ⟨w,wp,?_⟩
  intro U
  apply mul_eq_one_comm.mp
  ext a b
  have product : (U*Uᴴ) a b=((w a*w b:ℝ):ℂ)*∑ i,χ a (B.basis i)*star (χ b (B.basis i)) := by
    rw [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U,Matrix.of_apply,Matrix.conjTranspose_apply,star_mul,Complex.ofReal_mul,
      Complex.star_def,Complex.conj_ofReal]
    ring
  rw [product]
  by_cases eq : a=b
  · subst b
    have s : (∑ i,χ a (B.basis i)*star (χ a (B.basis i)))=(n a:ℂ) := by
      simp only [n,Complex.ofReal_sum,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,Complex.star_def]
      exact Finset.sum_congr rfl fun i _ => mul_comm ..
    rw [s,Matrix.one_apply_eq]
    exact_mod_cast (show w a*w a*n a=1 by
      unfold w
      rw [←mul_inv,←pow_two,Real.sq_sqrt (pos a).le,inv_mul_cancel₀ (pos a).ne'])
  · have z := B.character_orthogonality (χ a) (χ b) (distinct.ne eq)
    simp_rw [dual] at z
    rw [z,mul_zero,Matrix.one_apply_ne eq]

/-- For a commutative based ring with a full family of complex characters,
balancing and the flat Hopf-character Gauss sums imply unitarity. Here g
is the Gauss sum, θ the twists, d the dimensions and ρ the Hopf characters.
Repeated Hopf-character rows are allowed in the hypotheses. -/
theorem hopfMatrix_unitary (B : BasedRingData I A) (χ : I → A →+* ℂ)
    (distinct : Function.Injective χ)
    (dual : ∀ a i,χ a (B.basis (B.dual i))=star (χ a (B.basis i)))
    (e : I) (one : B.basis e=1) (ρ : I → A →+* ℂ) (d θ : I → ℂ) (S : Matrix I I ℂ)
    (g : ℂ) (gn : g≠0) (twist : ∀ i,‖θ i‖=1)
    (self : ∀ i,θ (B.dual i)*d (B.dual i)=θ i*d i)
    (row : ∀ i j,S i j=d i*ρ i (B.basis j)) (sym : ∀ i j,S i j=S j i)
    (balancing : ∀ i j, (∑ k,(B.coeff i j k:ℂ)*(θ k*d k))=θ i*θ j*S i j)
    (eigen : ∀ i,(∑ j,ρ i (B.basis j)*(θ j*d j))=g/θ i)
    (mass : ∑ i,‖d i‖^2=‖g‖^2) : Sᴴ*S=((‖g‖^2:ℝ):ℂ) • (1:Matrix I I ℂ) := by
  classical
  obtain ⟨w,wp,hU⟩ := normalizedCharacters B χ distinct dual e one
  let U := Matrix.of (fun i j => (w i:ℂ)*χ i (B.basis j))
  let h (i : I) := Classical.choose (characters_exhaustive B.basis χ distinct rfl (ρ i))
  have represents i : χ (h i)=ρ i := Classical.choose_spec (characters_exhaustive B.basis χ distinct rfl (ρ i))
  let b (i) := θ i*d i
  let P := Matrix.of (fun i j => ∑ k,(B.coeff k j i:ℂ)*b k)
  let value (i) := ∑ j,χ i (B.basis j)*b j
  have diag : U*P=diagonal value*U := by
    ext a j
    rw [Matrix.mul_apply,Matrix.diagonal_mul]
    change (∑ k,((w a:ℂ)*χ a (B.basis k))*(∑ l,(B.coeff l j k:ℂ)*b l))=value a*((w a:ℂ)*χ a (B.basis j))
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    dsimp [value];rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc
      _ = (w a*b l)*∑ k,(B.coeff l j k:ℂ)*χ a (B.basis k) := by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
      _ = _ := by rw [←B.character_mul_basis];ring
  have vacuum : ∀ i,P i e=b i := by
    intro i
    change (∑ k,(B.coeff k e i:ℂ)*b k)=b i
    simp [PositiveBasis.coeff,one,Module.Basis.repr_self,Finsupp.single_apply]
  have rel (i j) : P i j=θ (B.dual i)*θ j*S (B.dual i) j := by
    change (∑ k,(B.coeff k j i:ℂ)*b k)=_
    calc
      _ = ∑ k,(B.coeff j (B.dual i) (B.dual k):ℂ)*b (B.dual k) := by
        apply Finset.sum_congr rfl;intro k _
        rw [←B.coeff_cyclic k j (B.dual i),B.dual_involutive,show b (B.dual k)=b k from self k]
      _ = ∑ k,(B.coeff j (B.dual i) k:ℂ)*b k :=
        Equiv.sum_comp B.dual (fun k => (B.coeff j (B.dual i) k:ℂ)*b k)
      _ = _ := by rw [show (∑ k,(B.coeff j (B.dual i) k:ℂ)*b k)=_ from balancing j (B.dual i),sym j];ring
  let used := Finset.univ.image h
  let mode (i : I) : used := ⟨h (B.dual i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  let X : Matrix I used ℂ := .of fun i j => if mode i=j then θ (B.dual i)*d (B.dual i) else 0
  let Y : Matrix used I ℂ := .of fun a j => χ a (B.basis j)*θ j
  have factor : P=X*Y := by
    ext i j
    rw [rel,row,Matrix.mul_apply]
    simp only [X,Y,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mode,represents]
    ring
  have rank : P.rank≤used.card := by
    rw [factor]
    exact (Matrix.rank_mul_le_left X Y).trans (by simpa using X.rank_le_card_width)
  have G := flat_spectrum_of_vacuum U P hU e (fun i => by simp [U,one,(wp i).ne']) value diag g h
    (fun i => by simp only [value,represents,b,eigen,norm_div,twist,div_one]) gn rank (by
      simp only [vacuum,b,norm_mul,twist,one_mul];exact mass)
  exact gram_of_phase_permutation P S B.dual _ θ (fun i => twist (B.dual i)) twist rel _ G

end CatLib.BasedRingData
