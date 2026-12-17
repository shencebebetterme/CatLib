/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:03:44 +08:00
-/
module

public import CatLib.GroupTheory.CharacteristicSplit
public import CatLib.GroupTheory.PicardPairs
public import CatLib.GroupTheory.RootableUnits

/-! # The pointed Picard group for a symmetric braiding

In Example 5.16(iii) of Davydov–Nikshych the cases are interchanged.
The extra factor occurs when the distinguished order-two character
generates a direct summand, equivalently when it is not a square.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle CharacteristicPairing
attribute [local instance] finiteCharacters rootableByUnitsOfIsAlgClosed
open scoped Classical
universe u
variable {G k : Type u} [CommGroup G] [Field k] {q : quadraticForms G kˣ}
  {ε : G →* kˣ} (e : ∀ x, q.val x = ε x)

include e in
theorem order_two : ε * ε = 1 := by
  apply MonoidHom.ext
  intro x
  have h : (ε x)⁻¹ = ε x := by rw [← map_inv,← e,q.property.1,e]
  exact (congrArg (fun t => t * ε x) h.symm).trans (inv_mul_cancel _)

include e in
theorem symmetric_polar (x : G) : bilinear q x = 1 := by
  apply MonoidHom.ext
  intro y
  change polar q.val x y = 1
  rw [polar,e,e,e,map_mul,div_self']

variable [Finite G] [IsAlgClosed k] [CharZero k]

/-- Double duality converts the shift into a bicharacter whose diagonal
is evaluation on ε. -/
def symmetricEquiv (e : ∀ x, q.val x = ε x) :
    characteristicPairs ε kˣ ≃* fixed q := by
  let E := CommGroup.monoidHomMonoidHomEquiv G k
  let f (b : characteristicPairs ε kˣ) := E.toMonoidHom.comp b.val
  have h (b : characteristicPairs ε kˣ) : Admissible q (f b) := by
    intro χ
    rw [e]
    change χ (CommGroup.monoidHomMonoidHomEquiv G k (b.val χ)) =
      ε (CommGroup.monoidHomMonoidHomEquiv G k (b.val χ))
    simpa only [CommGroup.apply_monoidHomMonoidHomEquiv] using b.property χ
  let F (b : characteristicPairs ε kˣ) := (h b).element
  have t (b : characteristicPairs ε kˣ) (χ : G →* kˣ) :
      shift (F b) χ = E (b.val χ) := DFunLike.congr_fun (shift_element (h b)) χ
  have bij : Function.Bijective F := by
    constructor
    · intro b c eq
      apply Subtype.ext
      apply MonoidHom.ext
      intro χ
      exact E.injective ((t b χ).symm.trans ((congrArg (fun g => shift g χ) eq).trans (t c χ)))
    · intro g
      let b := E.symm.toMonoidHom.comp (shift g)
      have c : b ∈ characteristicPairs ε kˣ := by
        intro χ
        exact (admissible g χ).trans (e _)
      refine ⟨⟨b,c⟩,shift_injective (MonoidHom.ext fun χ => ?_)⟩
      exact (t ⟨b,c⟩ χ).trans (E.apply_symm_apply _)
  refine MulEquiv.mk' (Equiv.ofBijective F bij) fun b c => shift_injective (MonoidHom.ext fun χ => ?_)
  change shift (F (b*c)) χ = shift (F b * F c) χ
  rw [shift_mul,symmetric_polar e,map_one,div_one,t,t,t]
  exact map_mul E _ _

def signKernel (e : ∀ x, q.val x = ε x) :
    ScalarH2 (G →* kˣ) kˣ ≃* (value ε kˣ).ker :=
  (ScalarCocycle.alternatingEquiv _ _).trans (kernelEquiv _ (order_two e))

/-- Example 5.16(ii), also the nonsplit case of (iii). -/
def symmetric_square (e : ∀ x, q.val x = ε x) (sq : ∃ x, x ^ 2 = ε) :
    ScalarH2 (G →* kˣ) kˣ ≃* fixed q := by
  let E : (value ε kˣ).ker ≃* characteristicPairs ε kˣ :=
    { toFun := Subtype.val
      invFun b := ⟨b,trivial_of_square (order_two e) sq b⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  exact ((signKernel e).trans E).trans (symmetricEquiv e)

/-- Example 5.16(iii), corrected direct summand case. -/
def symmetric_nonsquare (e : ∀ x, q.val x = ε x) (ns : ¬ ∃ x, x ^ 2 = ε) :
    ScalarH2 (G →* kˣ) kˣ × Two ≃* fixed q :=
  ((MulEquiv.prodCongr (signKernel e) (MulEquiv.refl Two)).trans
    (extraEquiv (order_two e) ns k).some).trans (symmetricEquiv e)

include e in
/-- The two alternatives in Example 5.16 have different orders. -/
theorem symmetric_iff :
    Nonempty (ScalarH2 (G →* kˣ) kˣ ≃* fixed q) ↔ ∃ x, x ^ 2 = ε := by
  refine ⟨?_,fun sq => ⟨symmetric_square e sq⟩⟩
  rintro ⟨f⟩
  by_contra ns
  have c := Nat.card_congr (symmetric_nonsquare e ns).toEquiv
  rw [Nat.card_prod,Nat.card_congr f.toEquiv,show Nat.card Two = 2 by simp [Two]] at c
  let : Finite (fixed q) := Finite.of_injective (fun g : fixed q =>
    (g.val : G × (G →* kˣ) → G × (G →* kˣ))) (fun _ _ h => Subtype.ext (MulEquiv.ext (congrFun h)))
  have := Nat.card_pos (α := fixed q)
  omega

end CatLib.PointedPicard
