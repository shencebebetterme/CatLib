/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:50:17 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Diagram

/-! # The channel equations by number of empty slots

The same seven contractions are evaluated in scalars and in a polynomial
ring. The evaluation lemmas use only the additive and multiplicative
operations of the target, allowing sparse polynomial representatives.
-/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000


inductive Contraction where
  | cup (i j : Copy)
  | cap (i j : Copy)
  | trace (i j : Copy)
  | left (i j k l : Copy)
  | right (i j k l : Copy)
  | middle (i j k l : Copy)
  | pentagon (i j k l r q : Copy)

structure Channels (R : Type*) where
  mate : Copy → Copy
  C : R
  p : Copy → R
  q : Copy → R
  β : Copy → R
  e : Bool → R
  w : Copy → Copy → Copy → R
  act : Copy → Copy → R
  F : Copy → Copy → Copy → Copy → R

namespace Channels
variable {R S : Type*} [Add R] [Zero R] [Mul R]

def sum (f : Copy → R) : R :=
  (f (false,false) + f (false,true)) + (f (true,false) + f (true,true))

variable (A : Channels R)

local notation "π" => A.mate

/-- The two sides of the selected channel equation. -/
def contract : Contraction → R × R
  | .cup i j =>
      ((if π i = j then A.C * A.p i else 0) +
        sum (fun x => A.p x * (A.β (π x) * A.F i j x (π x))),0)
  | .cap i j =>
      ((if i = π j then A.q j * A.C else 0) +
        sum (fun x => A.F x (π x) i j * (A.β (π x) * A.q (π x))),0)
  | .trace i j =>
      ((if i = j then A.C * A.C else 0) +
        sum (fun x => A.p x * (A.w x (π x) i * A.w x (π x) j * A.F (π x) j (π x) i * A.q (π x))),0)
  | .left i j k l =>
      ((if k = l then if i = π j then A.q j * A.C else 0 else 0) +
        sum (fun x => sum fun y =>
          A.F x y i j * (A.w x y k * A.w x (π x) l * A.F (π x) l y k * A.q (π x))),
        if i = l then if j = π k then A.e i.1 * (A.w i j k * A.q k) else 0 else 0)
  | .right i j k l =>
      ((if π j = k then if i = l then A.C * A.p j else 0 else 0) +
        sum (fun x => A.p x * sum fun y =>
          A.w x (π x) i * A.w x y l * A.F y l (π x) i * A.F j k x y),
        if i = j then if π k = l then A.w j k l * A.p k else 0 else 0)
  | .middle i j l r =>
      ((if π l = r then if i = π j then A.q j * A.p l else 0 else 0) +
        sum (fun x => sum fun y => A.F x y i j * (A.β y * A.F l r x y)),
        if i = r then if j = l then A.act i l * A.β j * A.β i else 0 else 0)
  | .pentagon i j k l r q =>
      ((if π l = r then if k = q then if i = π j then A.q j * A.p l else 0 else 0 else 0) +
        sum (fun x => sum fun y => A.F x y i j * sum fun z =>
          A.w x y k * A.w x z q * A.F z q y k * A.F l r x z),
        sum fun x => A.act i l * (A.w i j k * A.w i l x * A.F l x j k) *
          (A.w l i x * A.w l r q * A.F r q i x))

def map (f : R → S) : Channels S where
  mate := A.mate
  C := f A.C
  p i := f (A.p i)
  q i := f (A.q i)
  β i := f (A.β i)
  e i := f (A.e i)
  w i j k := f (A.w i j k)
  act i j := f (A.act i j)
  F i j k l := f (A.F i j k l)

variable [Add S] [Zero S] [Mul S] (f : R → S)

omit [Zero R] [Mul R] [Zero S] [Mul S] in
private theorem map_sum (ha : ∀ x y, f (x + y) = f x + f y) (g : Copy → R) :
    f (sum g) = sum fun i => f (g i) := by simp only [sum,ha]

theorem map_contract (hz : f 0 = 0) (ha : ∀ x y, f (x + y) = f x + f y)
    (hm : ∀ x y, f (x * y) = f x * f y) (u : Contraction) :
    Prod.map f f (A.contract u) = (A.map f).contract u := by
  cases u <;> simp only [contract,Prod.map_apply,map,map_sum f ha,hz,ha,hm,apply_ite f]

end Channels
end CatLib.RankFour.TwoDTwo
