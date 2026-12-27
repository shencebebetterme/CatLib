/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:08:42 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardCell
public import CatLib.FusionCategory.Morita.TripleSchur
public import CatLib.FusionCategory.Grading.RegularNeutral

/-!
# The scalar action on a balanced threefold reassociation

The generating triples detect the automorphism of a bimodule functor.
A single nonzero pure tensor detects the scalar.

See quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard.Cell
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u

variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M N Q L R P : BrauerPicard k C} {U : Pairing M N L} {V : Pairing L Q P}
    {W : Pairing N Q R} {S : Pairing M R P}

def scale (r : kˣ) (a : Cell U V W S) : Cell U V W S := by
  refine ⟨scaleNatIso r a.val,?_⟩
  have ev (i) : (scaleNatIso r a.val).hom.app i = r • a.val.hom.app i := rfl
  let X := P.val
  have lmap (T : C) {m n : X.carrier} (f : m ⟶ n) : T ⊴ₗ (r • f) = r • (T ⊴ₗ f) := by
    let F := MonoidalLeftAction.actionLeft X.carrier T
    let : F.Linear k := (X.leftBy T).2
    exact F.map_units_smul r f
  have rmap (T : C) {m n : X.carrier} (f : m ⟶ n) : (r • f) ⊵ᵣ T = r • (f ⊵ᵣ T) := by
    let F := MonoidalRightAction.actionRight X.carrier T
    let : F.Linear k := (X.rightBy T).2
    exact F.map_units_smul r f
  constructor
  · intro T m n p
    erw [ev, ev, lmap, Linear.comp_units_smul, Linear.comp_units_smul,
      Linear.units_smul_comp, a.property.left]
  · intro T m n p
    erw [ev, ev, rmap, Linear.comp_units_smul, Linear.units_smul_comp,
      a.property.right]
  · intro T m n p
    erw [ev, ev, Linear.comp_units_smul, Linear.units_smul_comp, a.property.balance₁]
  · intro T m n p
    erw [ev, ev, Linear.comp_units_smul, Linear.comp_units_smul,
      Linear.units_smul_comp, a.property.balance₂]

instance : MulAction kˣ (Cell U V W S) where
  smul := scale
  one_smul a := by
    apply Subtype.ext
    apply Iso.ext
    exact NatTrans.ext (funext fun i => one_smul kˣ (a.val.hom.app i))
  mul_smul r s a := by
    apply Subtype.ext
    apply Iso.ext
    exact NatTrans.ext (funext fun i => mul_smul r s (a.val.hom.app i))

@[simp] theorem smul_app (r : kˣ) (a : Cell U V W S) (i) :
    (r • a).val.hom.app i = r • a.val.hom.app i := rfl

theorem smul_injective (a : Cell U V W S) : Function.Injective (fun r : kˣ => r • a) := by
  intro r s h
  obtain ⟨m,hm⟩ := M.property.exists_nonzero
  obtain ⟨n,hn⟩ := N.property.exists_nonzero
  obtain ⟨q,hq⟩ := Q.property.exists_nonzero
  have nz := V.not_isZero L.property Q.property P.property
    (U.not_isZero M.property N.property L.property hm hn) hq
  have ne : a.val.hom.app (m,n,q) ≠ 0 := by
    intro z
    apply nz
    exact (IsZero.iff_id_eq_zero _).mpr ((a.val.hom_inv_id_app (m,n,q)).symm.trans
      (by rw [z,zero_comp]))
  exact Units.ext (smul_left_injective k ne (congrArg (fun t : Cell U V W S =>
    t.val.hom.app (m,n,q)) h))

theorem existsUnique_smul (a b : Cell U V W S) : ∃! r : kˣ, r • a = b := by
  obtain ⟨r,h⟩ := a.property.exists_smul b.property P.property
  have e : r • a = b := by
    apply Subtype.ext
    apply Iso.ext
    exact NatTrans.ext (funext fun i => (h i.1 i.2.1 i.2.2).symm)
  exact ⟨r,e, fun s hs => smul_injective a (hs.trans e.symm)⟩

end CatLib.BrauerPicard.Cell
