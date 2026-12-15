module

public import CatLib.FusionCategory.Frobenius.LocalCodimension

/-! # Four consecutive marks with joint codimension at least four -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β


theorem extension_beyond {p q y m x z : S} (ok : S ⊆ Finset.Icc 1 n) (a : Gap p q) (b : z < p) (c : Gap y m) (d : Gap m x) (e : x < z) :
    Extension n r y x z m p q := by
  have l := a.lt
  have u := c.lt
  have w := d.lt
  refine ⟨a,.inl d,.inl c,(u.trans w).ne.symm,ne_of_lt e,by grind,?_,?_,?_⟩
  · intro i hi j hj
    have := c.out j
    have := d.out j
    unfold Separated
    grind
  · unfold Separated; grind
  intro H h hz
  have f (k : S) (hk : z < k) : T y x * (T m z * (T m k)⁻¹) * (T y x)⁻¹ ∈ H := by
    have t : CyclicFive (T y x) (T m z) (T x k) (T y z) (T m k) := by
      exact sorted_five ok u w e hk
    exact t.conjugate H (h _ _ (by grind) (by grind)) (h _ _ (by grind) (by grind)) hz
      (h _ _ (by grind) (by grind))
  have h' := H.mul_mem (H.inv_mem (f p b)) (f q (b.trans l))
  exact (show (T y x * (T m z * (T m p)⁻¹) * (T y x)⁻¹)⁻¹ *
    (T y x * (T m z * (T m q)⁻¹) * (T y x)⁻¹) =
    T y x * packetStep n r p q m * (T y x)⁻¹ by unfold packetStep; group) ▸ h'

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem four_kernel (size : 6 ≤ S.card)
    {a b c d : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d)
    (ranks : (¬ Thin (F a d)) ∨
      ((¬ Thin (F a c) ∨ ¬ Thin (F b d)) ∧ ∃ p q, d < p ∧ Gap p q)) :
    finrank ℂ (K {a,b,c,d}) + 4 ≤ finrank ℂ B + 1 := by
  let P : Finset S := {a,b,c,d}
  have a₁ := ab.lt
  have b₁ := bc.lt
  have c₁ := cd.lt
  have ha : a ∈ P := by simp [P]
  have hb : b ∈ P := by simp [P]
  have hc : c ∈ P := by simp [P]
  have hd : d ∈ P := by simp [P]
  have card : P.card = 4 := by
    simp [P,a₁.ne,b₁.ne,c₁.ne,(a₁.trans b₁).ne,(b₁.trans c₁).ne,(a₁.trans (b₁.trans c₁)).ne]
  suffices finrank ℂ (K P) + P.card ≤ finrank ℂ B + 1 by
    rw [card] at this
    rwa [show (P : Set S) = {a,b,c,d} by ext; simp [P]] at this
  have ca : F c a (v c) ≠ 0 := by rw [w.rules.symm]; exact (w.short ab bc).2
  have db : F d b (v d) ≠ 0 := by rw [w.rules.symm]; exact (w.short bc cd).2
  have done (t : S → ℂ) (u : B × ℂ) (eq : (∑ k, t k • v k) = u) (fix : u ∈ K P)
      (za : t a = 0) (zd : t d = 0) : ∀ k ∈ P, t k = 0 := by
    have zc := w.propagate eq (fix _ _ hc ha) ca za
    have zb := w.propagate eq (fix _ _ hb hd) (w.short bc cd).1 zd
    intro k hk
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hk
    grind
  rcases ranks with h|⟨h,p,q,dp,pq⟩
  · exact w.codimension_of_vanishing size ha hd (by grind) h done
  rcases h with h|h
  · apply w.codimension_of_vanishing size ha hc (by grind) h
    intro t u eq fix za _
    exact done t u eq fix za (w.bridge eq (extension_left w.ok a₁ bc cd dp pq) db
      (fix _ _ hd hb) (fix _ _ hd ha) za)
  apply w.codimension_of_vanishing size hb hd (by grind) h
  intro t u eq fix _ zd
  exact done t u eq fix (w.bridge eq (extension_beyond w.ok pq dp ab bc c₁)
    (w.short ab bc).1 (fix _ _ ha hc) (fix _ _ ha hd) zd) zd

theorem some_four (size : 6 ≤ S.card)
    {a b c d e f g : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d)
    (de : Gap d e) (ef : Gap e f) (fg : Gap f g) :
    finrank ℂ (K {a,b,c,d}) + 4 ≤ finrank ℂ B + 1 ∨
    finrank ℂ (K {b,c,d,e}) + 4 ≤ finrank ℂ B + 1 ∨
    finrank ℂ (K {c,d,e,f}) + 4 ≤ finrank ℂ B + 1 := by
  by_cases l : Thin (F a d)
  · by_cases h : Thin (F b d) ∧ Thin (F c e)
    · exact .inr (.inr (w.four_kernel size cd de ef
        (.inl (w.obstruction ab bc cd de ef l h.1 h.2))))
    exact .inr (.inl (w.four_kernel size bc cd de
      (.inr ⟨not_and_or.mp h,_,_,ef.lt,fg⟩)))
  exact .inl (w.four_kernel size ab bc cd (.inl l))

end WindowWitness
end CatLib.Frobenius.External.Chord
