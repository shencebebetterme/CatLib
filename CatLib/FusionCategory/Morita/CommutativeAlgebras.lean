/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:24:27 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RegularColumns
public import CatLib.TensorCategory.Condensation.BraidedModules
public import CatLib.TensorCategory.Module.AlgebraMorita
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TwoCategory.ChangeAlgebra

/-! # Morita equivalence for connected étale algebras

Any right module over a commutative algebra also has a compatible
left action via the braiding. Pull this action back across a fully
faithful module functor and use the internal end of the regular
module to obtain an algebra homomorphism in the opposite direction.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom MixedGram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A B : Mon C}

theorem RightModules.hom_of_fullyFaithful (sa : IsSeparableAlgebraObject A.X)
    (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1) [IsCommMonObj B.X]
    (F : RightModules A.X ⥤ RightModules B.X) [F.LeftLinear C] [F.Full] [F.Faithful] :
    Nonempty (B ⟶ A) := by
  let R := RightModules.regular A.X
  let : ModObj B.X (F.obj R) := Bimodule.left (RightModules.braidedBimodule B (F.obj R))
  let a := ModuleFunctor.liftModObj F B.X R
  let h := fusionWitness (C:=C) k R R
  obtain ⟨e⟩ := regular_end_iso k A sa conn (Iso.refl R) h
  exact ⟨(homActionEquiv B h).symm a ≫ e.inv⟩

namespace IsConnectedEtaleAlgebraObject

theorem iso_of_moduleEquivalence (ha : IsConnectedEtaleAlgebraObject k A.X)
    (hb : IsConnectedEtaleAlgebraObject k B.X)
    (E : ModuleEquivalence C (RightModules A.X) (RightModules B.X)) :
    Nonempty (A ≅ B) := by
  let := ha.1.1
  let := hb.1.1
  obtain ⟨f⟩ := RightModules.hom_of_fullyFaithful (A:=B) (B:=A) hb.1.2 hb.2 E.inverse.toFunctor
  obtain ⟨g⟩ := RightModules.hom_of_fullyFaithful (A:=A) (B:=B) ha.1.2 ha.2 E.toFunctor
  let := mono_of_connected k A B ha.1.2 ha.2 hb.2 f.hom
  let := mono_of_connected k B A hb.1.2 hb.2 ha.2 g.hom
  let := (LocallyFinite.finite_length (k:=k) B.X).isIso_of_mono (g.hom ≫ f.hom)
  let := epi_of_epi g.hom f.hom
  let : IsIso f.hom := isIso_of_mono_of_epi _
  exact ⟨Mon.mkIso (asIso f.hom) (IsMonHom.one_hom f.hom) (IsMonHom.mul_hom f.hom)⟩

theorem morita_iff_iso (ha : IsConnectedEtaleAlgebraObject k A.X)
    (hb : IsConnectedEtaleAlgebraObject k B.X) :
    AlgebraMoritaEquivalent A B ↔ Nonempty (A ≅ B) := by
  rw [algebraMoritaEquivalent_iff]
  exact ⟨fun ⟨E⟩ => iso_of_moduleEquivalence ha hb E,
    fun ⟨i⟩ => ⟨TwoCategory.rightModulesEquivalence i⟩⟩

end IsConnectedEtaleAlgebraObject
end CatLib
