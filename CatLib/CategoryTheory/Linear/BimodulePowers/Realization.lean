/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:32:57 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Labels


/-! # Evaluating coordinates by a single map from the free diagram

Choose on each consecutive interval an element of coordinate one and
send the generator there. All endpoint labels are then read by ordered
multiplication, even when the diagram has repeated vertices.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}
open CatLib.TensorNerve
variable {S : Type u} [Ring S] [Algebra k S] {m : ℕ}
local notation "𝓑" => Modules k R

abbrev startEdge (n : ℕ) : (⊥ : Fin (n+2)) ≤ (0 : Fin (n+1)).succ := bot_le
abbrev endEdge (n : ℕ) : (0 : Fin (n+1)).succ ≤ (⊤ : Fin (n+2)) := le_top

variable {X : Strings (Modules k R) (n+1)}

def attach (x : (X.edge (startEdge n)).X)
    (f : test k R n ⟶ (TensorNerve.tail 𝓑 n).obj X) : test k R (n+1) ⟶ X :=
  consMap (onGenerator _ x) f ≫ (rejoin X).hom

theorem attach_total (x : (X.edge (startEdge n)).X)
    (f : test k R n ⟶ (TensorNerve.tail 𝓑 n).obj X)
    (a : R) (p : power k R n) :
    underlying ((attach x f).app (bot_le : ⊥ ≤ ⊤)) (carrier k R (n+1) (join a p)) =
      glue X (startEdge n) (endEdge n) (left _ a x)
        (underlying (f.app (bot_le : ⊥ ≤ ⊤)) (carrier k R n p)) := by
  rw [carrier_join]
  change underlying ((onGenerator (X.edge (startEdge n)) x ⊗ₘ
    f.app (bot_le : ⊥ ≤ ⊤)) ≫ (X.mul (startEdge n) (endEdge n)).hom)
    (pair _ _ _ _) = _
  rw [underlying_comp, map_pair, onGenerator_tmul, right_one]
  rfl

namespace Coordinates

variable {X : Strings (Modules k R) n} {r : Fin (n+1) → R →ₐ[k] S}

theorem realize (c : Coordinates X r) :
    ∃ f : test k R n ⟶ X, ∀ p : power k R n,
      c.read (bot_le : ⊥ ≤ ⊤)
        (underlying (f.app (bot_le : ⊥ ≤ ⊤)) (carrier k R n p)) = contract r p := by
  induction n with
  | zero => exact ⟨(emptyIso X).hom, fun p => c.unit 0 p⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := c.reaches (startEdge n)
    obtain ⟨f,hf⟩ := ih (c.restrict (Fin.succOrderEmb (n+1)).toOrderHom)
    refine ⟨attach x f, fun p => ?_⟩
    induction p using tensor_induction with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | pure a p =>
      rw [attach_total, c.mul, c.read_left, hx, mul_one, contract_join]
      exact congrArg (r 0 a * ·) (hf p)

end Coordinates

theorem specialization (t : Cochains (𝟭 (Modules k R)) (Fin (n+1))) :
    underlying (t.asHom.app (test k R n)) (carrier k R n 1) =
      carrier k R n ((diagramEquiv k R n).symm t).val := by
  rw [diagramEquiv_symm, LinearEquiv.apply_symm_apply]

/-- Evaluate a cochain at an input with coordinate one. -/
theorem Coordinates.evaluate {X : Strings (Modules k R) n} {r : Fin (n+1) → R →ₐ[k] S}
    (c : Coordinates X r) (t : Cochains (𝟭 𝓑) (Fin (n+1))) :
    ∃ x : (X.edge (bot_le : ⊥ ≤ ⊤)).X, c.read _ x = 1 ∧
      c.read _ (underlying (t.asHom.app X) x) =
        contract r ((diagramEquiv k R n).symm t).val := by
  obtain ⟨f,hf⟩ := c.realize
  refine ⟨underlying (f.app (bot_le : ⊥ ≤ ⊤)) (carrier k R n 1),
    (hf 1).trans (contract_one _), ?_⟩
  have e : f.app (bot_le : ⊥ ≤ ⊤) ≫ t.asHom.app X =
      t.asHom.app (test k R n) ≫ f.app (bot_le : ⊥ ≤ ⊤) := t.asHom.naturality f
  erw [← underlying_comp, e, underlying_comp, specialization, hf]

end CatLib.BimodulePowers
