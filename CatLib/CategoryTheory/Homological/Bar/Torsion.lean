/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:06:41 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ShiftEquiv
public import CatLib.CategoryTheory.Homological.Relative.AbsoluteShift

/-! # Torsion in a relative syzygy and the comparison with Ext

Relative bar terms preserve an annihilating integer. Hence a
torsion-free coefficient receives only zero cochains from them.
Ordinary Ext can behave differently, even in degree two.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe w
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {X Y Z N : C} {r : ℤ} (k : Type*) [CommRing k] [Linear k C]

/-- A map from an object killed by `r` to one on which `r` is monic vanishes. -/
theorem hom_zero_of_torsion (hx : r • 𝟙 X = 0) [Mono (r • 𝟙 Y)] (f : X ⟶ Y) : f = 0 := by
  rw [← cancel_mono (r • 𝟙 Y), Preadditive.comp_zsmul, comp_id, zero_comp]
  simpa only [Preadditive.zsmul_comp, id_comp, zero_comp] using (hx =≫ f)

theorem torsion_vanishing {G : C ⥤ C} (ε : G ⟶ 𝟭 C) [G.Additive]
    (hx : r • 𝟙 X = 0) [Mono (r • 𝟙 N)] (n : ℕ) :
    Subsingleton ((complex ε X k N).homology n) := by
  let P := augmented ε X
  let := powerAdditive G (n+1)
  have he : r • 𝟙 (P.obj (n+1)) = 0 := by
    have e := congrArg (power G (n+1)).map hx
    rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero] at e
    exact e
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨f, rfl⟩ := P.classOf_surjective k N n x
  have h : f = 0 := Subtype.ext (hom_zero_of_torsion he f.val)
  rw [h, map_zero]

/-- A relatively projective presentation with an annihilated kernel. -/
theorem torsion_syzygy {U : C ⥤ D} {L : D ⥤ C} [Preadditive D] [U.Additive]
    (a : L ⊣ U) {i : X ⟶ Y} {q : Y ⟶ Z} (h : AllowableExact U i q)
    (p : IsProjectiveRelativeTo U Y) (hx : r • 𝟙 X = 0)
    [Mono (r • 𝟙 N)] (n : ℕ) : Subsingleton ((complex a.counit Z k N).homology (n+1)) := by
  let := a.left_adjoint_additive
  let := torsion_vanishing k a.counit (N := N) hx n
  exact (h.connect_surjective a k N n p).subsingleton

open Abelian

/-- A nonzero map into a quotient of a torsion-free object produces
a nonzero ordinary degree-two class. -/
theorem torsion_ext_two [HasExt.{w} C] {S T : ShortComplex C}
    (s : S.ShortExact) [Projective S.X₂] (t : T.ShortExact)
    (hx : r • 𝟙 S.X₁ = 0) [Mono (r • 𝟙 T.X₂)] (f : S.X₁ ⟶ T.X₃) (hf : f ≠ 0) :
    s.extClass.comp ((Ext.mk₀ f).comp t.extClass rfl) rfl ≠ (0 : Ext.{w} S.X₃ T.X₁ 2) := by
  intro he
  have h : (Ext.mk₀ f).comp t.extClass rfl = (0 : Ext.{w} S.X₁ T.X₁ 1) :=
    (Augmented.Resolves.shift_bijective ℤ T.X₁ 0 s).injective
      (he.trans (map_zero _).symm)
  obtain ⟨x, h⟩ := Ext.covariant_sequence_exact₃ S.X₁ t (Ext.mk₀ f) rfl h
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  rw [Ext.mk₀_comp_mk₀] at h
  apply hf
  rw [← (Ext.mk₀_bijective _ _).injective h, hom_zero_of_torsion hx g, zero_comp]

end CatLib.Bar
