/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:12:44 +08:00
-/
module

public import CatLib.Models.IzumiXu.Channels
public import CatLib.Models.IzumiXu.Translation

/-! # The unique intermediate channel of the Izumi–Xu line hexagon

Fusing a group label leaves at most one intermediate channel in the
half-braiding relation. The second slot of the incoming path becomes
the first slot of the intermediate path, including its copy index in
the multiplicity-six case. The remaining relation is an equality of
integer numerators in the original recoupling system.
-/

@[expose] public section
namespace CatLib.IzumiXu.Double
open Coeff FusionMultiplicity
set_option maxHeartbeats 2400000

variable (s : Branch)
local notation "Channels" => Path Label (Fin s.mult)

def frequency (a b : Label) : ℕ :=
  a.val * (if b.val < 3 then b.val else a.val)

def through (a : Fin 3) (d : Label) (x : Channels) : Channels :=
  (Translation.move 0 a d, x.2.2, 0)

abbrev num := (channels s).supported (numerator s)


private abbrev slot (a b c : Label) : Fin (rule s a b c) → Fin s.mult :=
  Fin.castLE ((channels s).bound a b c)

private theorem vanishes_valid : ∀ (a : Fin 3) (b c d x : Label)
    (i : Fin (rule s a.castSucc b x)) (j : Fin (rule s x c d))
    (z : Label) (k : Fin (rule s b c z)) (l : Fin (rule s a.castSucc z d)),
    let p : Channels := (x,slot s _ _ _ i,slot s _ _ _ j)
    let r : Channels := (z,slot s _ _ _ k,slot s _ _ _ l)
    r ≠ through s a d p → num s a.castSucc b c d p r = 0 := by
  cases s <;> decide +kernel

theorem vanishes (a : Fin 3) (b c d : Label) (x : Channels)
    (hx : (rules s).leftValid a.castSucc b c d x) (z : Channels)
    (ne : z ≠ through s a d x) : num s a.castSucc b c d x z = 0 := by
  by_contra h
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨w,q⟩ := Bool.and_eq_true_iff.mp ((channels s).supported_legal _ _ _ _ _ _ _ h).2
  exact h (vanishes_valid s a b c d x.1 ⟨_,of_decide_eq_true u⟩ ⟨_,of_decide_eq_true v⟩
    z.1 ⟨_,of_decide_eq_true w⟩ ⟨_,of_decide_eq_true q⟩ ne)

private theorem hexagon_valid : ∀ (a : Fin 3) (b c d i : Label)
    (j : Fin (rule s a.castSucc b i)) (k : Fin (rule s i c d))
    (l : Label) (m : Fin (rule s c a.castSucc l)) (n : Fin (rule s b l d)),
    let x : Channels := (i, slot s _ _ _ j, slot s _ _ _ k)
    let y : Channels := (l, slot s _ _ _ m, slot s _ _ _ n)
    let z := through s a d x
    times s (rot (frequency a.castSucc z.1) (num s a.castSucc b c d x z))
        (num s b c a.castSucc d z y) =
      times s scale (rot (frequency a.castSucc b + frequency a.castSucc c)
        (num s b a.castSucc c d x y)) := by
  cases s <;> decide +kernel

theorem hexagon_num : ∀ (a : Fin 3) (b c d : Label) (x : Channels),
    (rules s).leftValid a.castSucc b c d x → ∀ y : Channels,
    (rules s).rightValid b c a.castSucc d y →
    let z := through s a d x
    times s (rot (frequency a.castSucc z.1) (num s a.castSucc b c d x z))
        (num s b c a.castSucc d z y) =
      times s scale (rot (frequency a.castSucc b + frequency a.castSucc c)
        (num s b a.castSucc c d x y)) := by
  intro a b c d x hx y hy
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨w,q⟩ := Bool.and_eq_true_iff.mp hy
  exact hexagon_valid s a b c d x.1 ⟨_,of_decide_eq_true u⟩ ⟨_,of_decide_eq_true v⟩
    y.1 ⟨_,of_decide_eq_true w⟩ ⟨_,of_decide_eq_true q⟩

end CatLib.IzumiXu.Double
