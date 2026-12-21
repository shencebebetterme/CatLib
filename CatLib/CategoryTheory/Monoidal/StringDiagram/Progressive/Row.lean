/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:24:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Merge

/-! # Rows of disjoint through components and untouched wires -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
namespace Block
variable {a b x y z w : Boundary I}
variable {f g h i : Block I}
variable {l r s t : List I} {m n : ℕ}
variable {p q : List I}

/-- The index counts through boxes, leaving identity intervals free. -/
inductive Row : Block I → ℕ → Prop
  | id (s : List I) : Row (wires s) 0
  | cons {d e : Block I} {k} (l : List I) (D : Piece d) (x : d.src ≠ []) (y : d.tgt ≠ [])
      (E : Row e k) : Row (wires l * d * e) (k+1)

theorem Row.pad (l : List I) (H : Row f m) : Row (wires l * f) m := by
  cases H with
  | id s => rw [← wires_append]; exact .id _
  | cons p D x y E => rw [← mul_assoc,← mul_assoc,← wires_append]; exact .cons _ D x y E

theorem Row.mul (H : Row f m) (K : Row g n) : Row (f*g) (n+m) := by
  induction H with
  | id s => exact K.pad _
  | cons p D x y E ih => rw [mul_assoc]; exact .cons _ D x y ih

theorem Row.single (H : Piece f) (a : f.src ≠ []) (b : f.tgt ≠ []) : Row f 1 := by
  simpa using Row.cons [] H a b (Row.id [])

theorem Row.forest (H : Row f m) : ∃ n, Forest f n := by
  induction H with
  | id s => exact ⟨_,wires_forest s⟩
  | cons p D x y E ih =>
    obtain ⟨n,N⟩ := ih
    exact ⟨_,((wires_forest p).mul D).mul N⟩

/-- Either the input interval is free or one can expose a through component
meeting it as the very last box. -/
theorem Row.cut (H : Row f m) (e : f.tgt = l ++ s ++ r) :
    (∃ (a b : Block I) (i j : ℕ), Row a i ∧ Row b j ∧ a.tgt = l ∧ b.tgt = r ∧
      f = a * wires s * b) ∨
    (∃ (a d : Block I) (p q : List I) (j : ℕ), Row a j ∧ j < m ∧ Piece d ∧ d.tgt ≠ [] ∧
      a.tgt = p ++ d.src ++ q ∧ f = (a ≫ᵇ strip p d q) ∧ Overlap p d.tgt q l s r) := by
  induction H generalizing l r with
  | id x =>
    rw [tgt_wires] at e
    exact Or.inl ⟨_,_,_,_,.id l,.id r,tgt_wires _,tgt_wires _,by rw [e,wires_append,wires_append]⟩
  | @cons d b k p D x y B ih =>
    simp only [tgt_mul,tgt_wires] at e
    rcases intervals e with ⟨z,rfl,w⟩ | ⟨z,rfl,rfl⟩ | o
    · rcases ih w with ⟨a,c,i,j,A,C,t,u,h⟩ | ⟨a,c,L,R,j,A,jk,C,n,t,u,O⟩
      · exact Or.inl ⟨_,_,_,_,.cons p D x y A,C,by simp [t],u,by simp [h,mul_assoc]⟩
      · right
        refine ⟨_,_,_,_,_,.cons p D x y A,Nat.succ_lt_succ jk,C,n,?_,?_,
          O.addLeft (p ++ d.tgt)⟩
        · simp [t]
        · rw [u]
          simp only [strip,wires_append,mul_assoc]
          rw [interchange (by simp) (by simp [t]),interchange (by simp) (by simp [t]),
            stack_wires (tgt_wires _),wires_right]
    · left
      refine ⟨_,_,_,_,.id l,.cons z D x y B,tgt_wires _,by simp,?_⟩
      simp only [wires_append,mul_assoc]
    · right
      refine ⟨_,_,p,b.tgt,k,B.pad (p ++ d.src),Nat.lt_succ_self _,D,y,?_,?_,o⟩
      · simp
      · rw [strip,wires_append,interchange (by simp) (by simp),
          interchange (by simp) (by simp),wires_right,wires_left,stack_wires (tgt_wires _)]

end Block
end CatLib.StringDiagram
