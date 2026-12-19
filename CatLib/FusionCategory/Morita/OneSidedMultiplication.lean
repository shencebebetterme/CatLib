/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:18:29 +08:00
-/
module

public import CatLib.FusionCategory.Morita.OneSidedTransport
public import CatLib.FusionCategory.Morita.CenterMultiplication

/-! # Composition of induction symmetries under relative tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open FusionCenter DualModuleCategory MonoidallyIsomorphic
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private theorem conjugate_mul {B : Type*} [Category* B] [MonoidalCategory B]
    (L F G : B ⥤ B) [L.Monoidal] [F.Monoidal] [G.Monoidal]
    (u : MonoidallyIsomorphic (L ⋙ L) (𝟭 B)) :
    MonoidallyIsomorphic ((L ⋙ F ⋙ L) ⋙ L ⋙ G ⋙ L) (L ⋙ (F ⋙ G) ⋙ L) := by
  have e : MonoidallyIsomorphic (𝟭 B ⋙ G ⋙ L) (G ⋙ L) :=
    ⟨(G ⋙ L).leftUnitor,inferInstanceAs (NatTrans.IsMonoidal (G ⋙ L).leftUnitor.hom)⟩
  have commute : MonoidallyIsomorphic (L ⋙ L ⋙ G ⋙ L) (G ⋙ L) :=
    (assoc _ _ _).symm.trans ((u.whiskerRight _).trans e)
  exact (assoc _ _ _).trans <| (((assoc _ _ _).trans <|
    (commute.whiskerLeft F).trans (assoc F G L).symm).whiskerLeft L)

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
  {M N P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C}
attribute [local instance] linearModule
local notation "E" => exchange C

def IsOneSided.stabilizer (a : M.HasInverse) (s : M.IsOneSided) :
    BraidedAutEquivClass.trivialOn k (Center.ofBraided C) :=
  ⟨BraidedAutEquivClass.of (s.symmetry a),s.symmetry_mem a⟩

/-- The first interface transports central objects to the middle, then
the second transports them out. This gives the order of composition below. -/
theorem IsOneSided.stabilizer_product (t : BraidingTwist C)
    (a : M.HasInverse) (b : N.HasInverse) (c : P.HasInverse)
    (s : M.IsOneSided) (r : N.IsOneSided) (p : P.IsOneSided)
    (T : BimoduleTensorProduct.{u,u+1} k C C C M.carrier N.carrier P.carrier) :
    p.stabilizer c = r.stabilizer b * s.stabilizer a := by
  have h : MonoidallyIsomorphic c.centerEquivalence.equiv.functor
      (a.centerEquivalence.equiv.functor ⋙ b.centerEquivalence.equiv.functor) :=
    T.centerEquivalence_isomorphic a b c
  apply Subtype.ext
  change BraidedAutEquivClass.of (p.symmetry c) = BraidedAutEquivClass.of (r.symmetry b) *
    BraidedAutEquivClass.of (s.symmetry a)
  rw [BraidedAutEquivClass.of_mul,BraidedAutEquivClass.of_eq_iff]
  apply MonoidallyIsomorphic.symm
  exact ((s.symmetry_transport a).whiskerRight _).trans <|
    ((r.symmetry_transport b).whiskerLeft _).trans <|
    (conjugate_mul _ _ _ (exchange_square t)).trans <|
    ((h.symm.whiskerRight (E)).whiskerLeft (E)).trans (p.symmetry_transport c).symm

/-- Equation (24) on relative products of invertible one-sided bimodules. -/
theorem IsOneSided.boundary_product (t : BraidingTwist C)
    (a : M.HasInverse) (b : N.HasInverse) (c : P.HasInverse)
    (s : M.IsOneSided) (r : N.IsOneSided) (p : P.IsOneSided)
    (T : BimoduleTensorProduct.{u,u+1} k C C C M.carrier N.carrier P.carrier) :
    restrictionHom k C (p.stabilizer c) =
      restrictionHom k C (r.stabilizer b) * restrictionHom k C (s.stabilizer a) := by
  rw [stabilizer_product t a b c s r p T,map_mul]

end CatLib.FiniteSemisimpleBimoduleCategory
