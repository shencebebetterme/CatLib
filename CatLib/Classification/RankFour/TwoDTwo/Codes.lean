/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:17:00 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Spectrum

/-! # Enumerating the finite spectra

The six bits are followed by four ternary rotation indices. We only
keep increasing rotation indices within each repeated slide eigenspace.
-/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000


namespace Spectrum

def digits (i j k l : Fin 3) (a : Copy) : Fin 3 :=
  if a.1 then if a.2 then l else k else if a.2 then j else i

theorem digits_eq (f : Copy → Fin 3) :
    digits (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) = f := by
  funext i
  rcases i with ⟨_|_,_|_⟩ <;> rfl

instance : DecidableEq Spectrum := fun X Y =>
  decidable_of_iff (X.line = Y.line ∧ X.skew = Y.skew ∧ X.transpose = Y.transpose ∧
    X.split = Y.split ∧ X.lower = Y.lower ∧ X.upper = Y.upper ∧ ∀ i, X.angle i = Y.angle i)
    ⟨by
      rcases X with ⟨a,b,c,d,e,f,g⟩
      rcases Y with ⟨u,v,w,x,y,z,l⟩
      rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,h⟩
      rw [show g = l from funext h],
    by rintro rfl; simp⟩

def flags (X : Spectrum) : ℕ :=
  32*X.line.toNat + 16*X.skew.toNat + 8*X.transpose.toNat +
    4*X.split.toNat + 2*X.lower.toNat + X.upper.toNat

def code (X : Spectrum) : ℕ :=
  81*X.flags + 27*(X.angle (false,false)).val + 9*(X.angle (false,true)).val +
    3*(X.angle (true,false)).val + (X.angle (true,true)).val

def digit (n : ℕ) : Fin 3 := ⟨n % 3,Nat.mod_lt _ (by decide)⟩

def decode (n : ℕ) : Spectrum :=
  let b := n / 81
  ⟨b.testBit 5,b.testBit 4,b.testBit 3,b.testBit 2,b.testBit 1,b.testBit 0,
    digits (digit (n / 27)) (digit (n / 9)) (digit (n / 3)) (digit n)⟩

set_option maxRecDepth 16000 in
theorem code_spec (X : Spectrum) : X.code < 5184 ∧ decode X.code = X := by
  have h : ∀ a b c d e f i j k l,
      let Y : Spectrum := ⟨a,b,c,d,e,f,digits i j k l⟩
      Y.code < 5184 ∧ decode Y.code = Y := by decide +kernel
  have q := h X.line X.skew X.transpose X.split X.lower X.upper
    (X.angle (false,false)) (X.angle (false,true)) (X.angle (true,false)) (X.angle (true,true))
  rw [digits_eq] at q
  exact q

def orderedPair (X : Spectrum) (g : Bool) : Bool :=
  X.color (g,false) != X.color (g,true) || X.angle (g,false) ≤ X.angle (g,true)

def valid (X : Spectrum) : Bool := X.admissible && X.orderedPair false && X.orderedPair true

/-- The spectral data left by the channel equations. -/
def standard : Spectrum := ⟨true,true,false,true,false,true,fun _ => 0⟩

theorem standard_valid : standard.valid = true := by decide +kernel

end Spectrum
end CatLib.RankFour.TwoDTwo
