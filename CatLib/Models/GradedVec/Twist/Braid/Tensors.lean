/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:54:37 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Vectors
public import CatLib.Models.GradedVec.Twist.Braid.Monomial

/-! # Spanning decorated tensors in the twisted center -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open CategoryTheory MonoidalCategory BraidedCategory GradedVec TwistedGradedVec ArtinBraid
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {X Y Z : Center (TwistedGradedVec ω h)}
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "C" => Center (TwistedGradedVec ω h)

variable {n : ℕ}

/-- Every homogeneous vector can be encoded by starting at its own degree,
even for an unnormalized cocycle. -/
theorem strand_surjective (v : Vec X) : ∃ x : Label X, ∃ a : G × G, strand x a = v := by
  classical
  obtain ⟨a,v⟩ := v
  let t := centralTransport X 1 (show a*1=1*a by simp)
  let x : Label X := Function.update (fun _ => 0) a (t.symm v)
  refine ⟨x,(a,1),?_⟩
  have e : degree (a,1) = a := by simp [degree,rightConjugation]
  have gen (b : G) (q : a*1=1*b) (p : b = a) :
      (⟨b,centralTransport X 1 q (x a)⟩ : Vec X) = ⟨a,v⟩ := by
    subst b
    change (⟨a,t (x a)⟩ : Vec X) = _
    simp [x]
  exact gen _ _ e

abbrev power (X : Center (TwistedGradedVec ω h)) (n : ℕ) :=
  InvolutiveCrossing.power (tensorRight X) (𝟙_ (Center (TwistedGradedVec ω h))) n

abbrev tail {A : Type*} (x : Fin (n+1) → A) : Fin n → A := fun j => x j.succ

@[simp] theorem tail_cons {A : Type*} (x : A) (w : Fin n → A) :
    tail (Fin.cons x w) = w := by funext j; exact Fin.cons_succ ..

def pack (u : Fiber (𝟙_ (Center (TwistedGradedVec ω h))) 1) :
    {n : ℕ} → (Fin n → Label X) → Word G n → Vec (power X n)
  | 0, _, _ => ⟨1,u⟩
  | _+1, x, w => joinVec (pack u (tail x) (tail w)) (strand (x 0) (w 0))

def total : {n : ℕ} → Word G n → G
  | 0, _ => 1
  | _+1, w => total (tail w) * degree (w 0)

theorem pack_degree (u : Fiber (𝟙_ C) 1) (x : Fin n → Label X) (w : Word G n) :
    (pack u x w).1 = total w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,total]; exact congrArg (· * degree (w 0)) (ih _ _)

theorem pack_induction (P : Vec (power X n) → Prop)
    (zero : ∀ g, P ⟨g,0⟩)
    (add : ∀ g (x y : Fiber (power X n) g), P ⟨g,x⟩ → P ⟨g,y⟩ → P ⟨g,x+y⟩)
    (pure : ∀ u x w, P (pack u x w)) (v : Vec (power X n)) : P v := by
  obtain ⟨g,v⟩ := v
  induction n generalizing g with
  | zero =>
    by_cases hg : g = 1
    · subst g; exact pure v Fin.elim0 Fin.elim0
    · have sub := ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G g hg)
      rw [show v = 0 from sub.elim _ _]
      exact zero _
  | succ n ih =>
    refine convolution_induction (underlying (power X n)) (underlying X) g
      (fun v => P ⟨g,v⟩) (zero g) (add g) ?_ v
    intro a b e z y
    subst g
    change P (joinVec (X := power X n) (Y := X) ⟨a,z⟩ ⟨b,y⟩)
    obtain ⟨x,t,eq⟩ := strand_surjective (X := X) ⟨b,y⟩
    rw [← eq]
    refine ih (fun r => P (joinVec r (strand x t))) ?_ ?_ ?_ a z
    · intro d
      dsimp only [joinVec]
      rw [pureTensor_zero_left]
      exact zero _
    · intro d r s hr hs
      dsimp only [joinVec]
      rw [pureTensor_add_left]
      exact add _ _ _ hr hs
    · intro u l w
      simpa only [pack,tail_cons,Fin.cons_zero] using
        pure u (Fin.cons x l) (Fin.cons t w)

theorem pack_ext {f g : power X n ⟶ Y}
    (eq : ∀ u x w, send f (pack u x w) = send g (pack u x w)) : f = g := by
  apply Center.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro v
  have e := pack_induction (X := X) (n := n) (fun z => send f z = send g z)
    (by intro d; simp [send]) (by
      intro d x y hx hy
      simp only [send,Sigma.mk.injEq,heq_eq_eq,true_and,map_add] at *
      rw [hx,hy]) eq ⟨a,v⟩
  exact eq_of_heq (Sigma.mk.inj e).2

end CatLib.TwistedBraid
