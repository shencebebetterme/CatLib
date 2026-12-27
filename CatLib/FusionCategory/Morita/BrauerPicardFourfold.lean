/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:14:41 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardMoves
public import CatLib.FusionCategory.Morita.BalancedSchur

/-! # Descent to the fourth relative tensor product

The three balanced universal properties allow the pentagon loop to
descend to the identity functor on the edge joining the endpoints.
Left linearity then forces a single scalar on all fourfold tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard.PreSimplex
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {ι : Type} [Preorder ι] (x : PreSimplex k C ι)
    {i j l m n o : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m} {s : m ≤ n} {t : n ≤ o}

local infixr:70 " ⋆ " => x.mul
local infixr:81 " ◁ " => x.left
local infixl:81 " ▷ " => x.right

variable (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n)

/-- A presentation by tensors of four objects on consecutive edges. -/
def fourGenerators :=
  (((BalancedGenerators.single C C (x.Obj p)).mul (x.triangle p q).outer).mul
    (x.triangle (p.trans q) r).outer).mul (x.triangle ((p.trans q).trans r) s).outer

theorem fourGenerators_isDense : (x.fourGenerators p q r s).IsDense k :=
  (((BalancedGenerators.single_isDense k).mul (x.triangle p q) (x.edge _ _ p).val.rightBy).mul
    (x.triangle (p.trans q) r) (x.edge _ _ (p.trans q)).val.rightBy).mul
      (x.triangle ((p.trans q).trans r) s) (x.edge _ _ ((p.trans q).trans r)).val.rightBy

abbrev Four := ((x.Obj p × x.Obj q) × x.Obj r) × x.Obj s
variable {p q r s}
local notation "word" => x.fourGenerators p q r s

def wordLoop (a : x.Four p q r s) : (word).obj a ⟶ (word).obj a :=
  (x.loop a.1.1.1 a.1.1.2 a.1.2 a.2).hom

/-- The four slots and all three balancing arrows intertwine the loop. -/
theorem wordLoop_naturality (a b : x.Four p q r s) (f : (word).obj a ⟶ (word).obj b)
    (hf : (word).arrow a b f) :
    f ≫ x.wordLoop b = x.wordLoop a ≫ f := by
  cases hf with
  | first i j f hf z =>
    cases hf with
    | first i j f hf y =>
      cases hf with
      | first w w' f _ b => exact x.loop_naturality f (𝟙 b) (𝟙 y) (𝟙 z)
      | second w f => exact x.loop_naturality (𝟙 w) f (𝟙 y) (𝟙 z)
      | balance w T b =>
        simp only [BalancedGenerators.shift, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
          BalancedGenerators.single, Iso.refl_inv]
        erw [((x.triangle p q).tensor.obj.first b).map_id, Category.id_comp]
        exact x.loop_balance₁ T w b y z
    | second i f =>
      obtain ⟨w,b⟩ := i
      have h := x.loop_naturality (𝟙 w) (𝟙 b) f (𝟙 z)
      rw [x.map_id] at h
      exact h
    | balance i T y =>
      obtain ⟨w,b⟩ := i
      exact x.loop_balance₂ T w b y z
  | second i f =>
    obtain ⟨⟨w,b⟩,y⟩ := i
    have h := x.loop_naturality (𝟙 w) (𝟙 b) (𝟙 y) f
    rw [x.map_id,x.map_id] at h
    exact h
  | balance i T z =>
    obtain ⟨⟨w,b⟩,y⟩ := i
    exact x.loop_balance₃ T w b y z

theorem wordLoop_left (T : C) (i : x.Four p q r s) :
    ((word).leftIso T i).hom ≫ x.wordLoop ((word).left T i) =
      T ⊴ₗ x.wordLoop i ≫ ((word).leftIso T i).hom := by
  obtain ⟨⟨⟨w,b⟩,y⟩,z⟩ := i
  simp only [fourGenerators, BalancedGenerators.mul, BalancedGenerators.single, Iso.trans_hom,
    Functor.mapIso_hom, Iso.refl_hom]
  erw [((x.triangle p q).tensor.obj.first b).map_id, Category.comp_id]
  exact x.loop_left T w b y z

theorem hom_ne_zero_of_iso {a b : x.Obj p} (ha : ¬ IsZero a) (f : a ⟶ b) [IsIso f] :
    f ≠ 0 := by
  intro z
  exact ha ((IsZero.iff_id_eq_zero _).mpr ((IsIso.hom_inv_id f).symm.trans (by rw (occs := .pos [1]) [z]; rw [zero_comp])))

theorem exists_nonzero_four (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) :
    ∃ (a : x.Obj p) (b : x.Obj q) (c : x.Obj r) (d : x.Obj s), ¬ IsZero (((a ⋆ b) ⋆ c) ⋆ d) := by
  obtain ⟨a,ha⟩ := (x.edge _ _ p).property.exists_nonzero
  obtain ⟨b,hb⟩ := (x.edge _ _ q).property.exists_nonzero
  obtain ⟨c,hc⟩ := (x.edge _ _ r).property.exists_nonzero
  obtain ⟨d,hd⟩ := (x.edge _ _ s).property.exists_nonzero
  exact ⟨a,b,c,d,x.nonzero (x.nonzero (x.nonzero ha hb) hc) hd⟩

theorem loop_scalar (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) :
    ∃ z : kˣ, ∀ (a : x.Obj p) (b : x.Obj q) (c : x.Obj r) (d : x.Obj s),
      x.longPath a b c d = z • x.shortPath a b c d := by
  obtain ⟨z,hz⟩ := (x.fourGenerators_isDense p q r s).end_scalar
    (x.edge i n _).property x.wordLoop x.wordLoop_naturality x.wordLoop_left
  have h (a : x.Obj p) (b : x.Obj q) (c : x.Obj r) (d : x.Obj s) :
      x.longPath a b c d = z • x.shortPath a b c d := by
    have e : (x.loop a b c d).hom = z • 𝟙 _ := hz (((a,b),c),d)
    rw [← x.loop_shortPath, e, Linear.smul_comp, Category.id_comp]
  have nz : z ≠ 0 := by
    obtain ⟨a,b,c,d,ha⟩ := x.exists_nonzero_four p q r s
    intro he
    exact x.hom_ne_zero_of_iso ha (x.longPath a b c d) ((h a b c d).trans
      (by rw [he,zero_smul]))
  exact ⟨Units.mk0 z nz, h⟩

end CatLib.BrauerPicard.PreSimplex
