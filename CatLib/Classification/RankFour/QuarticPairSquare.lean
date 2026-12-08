module

public import CatLib.Classification.RankFour.QuarticPairAction
public import CatLib.NumberTheory.FixedIntegers

/-! # The square class of the paired quartic discriminants

For the Klein four action the product of the two differences is fixed.
For the cyclic action it changes sign exactly when the two blocks are
interchanged. Multiplication by a difference of pair sums or products
therefore supplies a fixed algebraic integer.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside

private theorem pair_invariants {R : Type*} [CommRing R] (x : Fin 4 → R)
    (e g : Equiv.Perm (Fin 4)) (odd : Bool) (p : pairPattern e g odd)
    (σ : R →+* R) (move : ∀ i, σ (x i) = x (g i)) :
    let a:=x (e 0); let b:=x (e 1); let c:=x (e 2); let d:=x (e 3)
    let y:=(a-b)*(c-d)
    σ (a*b+c*d)=a*b+c*d ∧ if odd then
      σ (y*(a+b-c-d))=y*(a+b-c-d) ∧ σ (y*(a*b-c*d))=y*(a*b-c*d)
    else σ y=y := by
  cases odd <;> simp only [pairPattern,Bool.false_eq_true,ite_false,ite_true] at p ⊢
  all_goals rcases p with p | p | p | p
  all_goals obtain ⟨h0,h1,h2,h3⟩ := p
  all_goals simp only [map_add,map_mul,map_sub,move,h0,h1,h2,h3]
  all_goals repeat' first | constructor | ring

/-- The action gives an integer sum of the two pair products and the
integer square-root witnesses for either J or both J times the
squared differences of pair sums and pair products. -/
theorem integral_pair_discriminants (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4))
    (transitive : ∀ i j, ∃ σ, ρ σ i=j) (comm : ∀ σ τ, Commute (ρ σ) (ρ τ))
    (x : Fin 4 → ℂ) (integral : ∀ i, IsIntegral ℤ (x i))
    (move : ∀ σ i, σ (x i) = x (ρ σ i)) :
    ∃ e : Equiv.Perm (Fin 4), e 0=0 ∧
      let a:=x (e 0); let b:=x (e 1); let c:=x (e 2); let d:=x (e 3)
      let y:=(a-b)*(c-d)
      (∃ z : ℤ, (z:ℂ)=a*b+c*d) ∧
      ((∃ m : ℤ, (m:ℂ)=y) ∨ (∃ m : ℤ, (m:ℂ)=y*(a+b-c-d)) ∧ (∃ n : ℤ, (n:ℂ)=y*(a*b-c*d))) := by
  obtain ⟨e,e0,odd,patterns⟩ := exists_pair_pattern ρ transitive comm
  refine ⟨e,e0,?_⟩
  let a := x (e 0); let b := x (e 1); let c := x (e 2); let d := x (e 3)
  let y := (a-b)*(c-d)
  have ia : IsIntegral ℤ a := integral _
  have ib : IsIntegral ℤ b := integral _
  have ic : IsIntegral ℤ c := integral _
  have id : IsIntegral ℤ d := integral _
  have iy : IsIntegral ℤ y := (ia.sub ib).mul (ic.sub id)
  have descent := fun σ => pair_invariants x e (ρ σ) odd (patterns σ) σ.toRingHom (move σ)
  refine ⟨integer_of_fixed_complex ((ia.mul ib).add (ic.mul id)) (fun σ => (descent σ).1),?_⟩
  cases odd
  · exact Or.inl (integer_of_fixed_complex iy (fun σ => (descent σ).2))
  · exact Or.inr ⟨integer_of_fixed_complex (iy.mul (((ia.add ib).sub ic).sub id)) (fun σ => (descent σ).2.1),
      integer_of_fixed_complex (iy.mul ((ia.mul ib).sub (ic.mul id))) (fun σ => (descent σ).2.2)⟩

end CatLib.RankFour.QuarticBounds.Outside
