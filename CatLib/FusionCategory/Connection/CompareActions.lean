/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:05:52 +08:00
-/
module

public import CatLib.FusionCategory.Connection.ActionIso

/-! # Comparing actions by their multiplicity-free connection cells -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category ActionComparison
local infixl:77 " ⊙ " => ActionComparison.step

variable {I : Type*} [Fintype I] {R S : I → I → Prop}
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {V : I → C} {W : I → D} {X G : C ⥤ C} {Y H : D ⥤ D}
    {F : C ⥤ D} (e : ∀ i, W i ≅ F.obj (V i))
    (h : Vertical V X R) (l : Vertical W Y R)

/-- The action intertwiner respects the given inclusion and projection on every edge. -/
structure Matched (p : F ⋙ Y ≅ X ⋙ F) : Prop where
  into (x j : I) : TransportSquare.Commutes (e j) (e x ⊙ p) (h.into x j) (l.into x j)
  out (x j : I) : TransportSquare.Commutes (e x ⊙ p) (e j) (h.out x j) (l.out x j)

variable {k : Type*} [Field k] [Linear k C] [Linear k D] [F.Additive] [F.Linear k]
    (d : SchurGenerators k I C) (hd : d.obj = V) (b : Basis k V) (c : Basis k W)

include hd b c in
theorem match_edges [X.Additive] [Y.Additive] [X.Linear k] [Y.Linear k] :
    ∃ p, Matched e h l p := by
  let U (x : I) := Vertical.assembleIso l h (𝟭 D) F c b e x
  have gen := d.exists_natIso (F ⋙ Y) (X ⋙ F)
  rw [hd] at gen
  obtain ⟨p,xp⟩ := gen (fun x => (Y.mapIso (e x)).symm ≪≫ U x)
  have eq (x : I) : e x ⊙ p = U x := by
    apply Iso.ext
    change Y.map (e x).hom ≫ p.hom.app _ = _
    rw [xp]
    simp
  refine ⟨p,⟨fun x j => ?_, fun x j => ?_⟩⟩
  · rw [eq]
    exact Vertical.assemble_into l h (𝟭 D) F c e x j
  · rw [eq]
    exact (Vertical.assemble_out l h (𝟭 D) F b e x j).symm

variable {e h l} {g : Vertical V G S} {r : Vertical W H S}
    {p : F ⋙ Y ≅ X ⋙ F} {q : F ⋙ H ≅ G ⋙ F}
    {φ : G ⋙ X ≅ X ⋙ G} {ψ : H ⋙ Y ≅ Y ⋙ H}

include hd in
/-- Equality of connection cells makes the two intertwiners compatible with
the given commutation isomorphisms on every object. -/
theorem Matched.crossing [Y.Additive] [H.Additive] [G.Additive]
    (hp : Matched e h l p) (hq : Matched e g r q)
    (same : ∀ x j v z, cell b h g φ x j v z = cell c l r ψ x j v z) (A : C) :
    At (mul q p) (mul p q) φ.hom ψ.hom A := by
  apply At.of_generators d
  rw [hd]
  intro x
  apply (at_iff (e x) _ _ _ _).mpr
  rw [step_mul,step_mul]
  unfold TransportSquare.Commutes
  apply r.map_into_ext Y x
  intro v
  apply l.map_into_ext (𝟭 D) v
  intro z
  apply h.map_out_ext (G ⋙ F) x
  intro j
  have s := (hp.into v z).comp ((hq.into x v).map p)
  have t := (hp.out x j).map q
  have a := (hq.into j z).smul (cell b h g φ x j v z)
  have u := a.congr (cell_into b h g φ x j v z)
    ((cell_into c l r ψ x j v z).trans (by rw [same]))
  unfold TransportSquare.Commutes at s t u
  simp only [Functor.id_map,Functor.comp_map,assoc]
  rw [← t]
  simp only [assoc,Functor.map_comp] at s u
  rw [reassoc_of% s]
  simpa only [assoc] using u

end CatLib.Connection
