module

public import Lib.BrumerStark.RitterWeiss.GlobalSmoothIdeles
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.InfiniteGaloisAction
import Lib.Adelic.Adeles.Basic
import Mathlib.Tactic.Lemma

/-!
# Local–Global Coordinate Maps on `(S, T)`-Smoothed Ideles

Helper module for `Lib.BrumerStark.RitterWeiss.GlobalDiagram` constructing the local inclusion
and projection morphisms between `smoothIdelesRepAux F H S T` and the local unit/integral-unit
representations at finite and infinite places, together with cross-place vanishing lemmas.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise AdicCompletionExtension TensorProduct

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

omit [NumberField F] [NumberField H] [IsGalois F H] in
lemma liesOver_under_eq {v₁ v₂ : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (h₁ : w.asIdeal.LiesOver v₁.asIdeal) (h₂ : w.asIdeal.LiesOver v₂.asIdeal) : v₁ = v₂ :=
  HeightOneSpectrum.ext (h₁.1.trans h₂.1.symm)

omit [IsGalois F H] in
open Classical in
lemma not_dvd_smoothingModulusT_of_notMem {v : HeightOneSpectrum (𝓞 F)}
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hvT : v ∉ T)
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    ¬ w.asIdeal ∣ (smoothingModulusT F H T).finitePart := by
  intro hdvd; change w.asIdeal ∣ ∏ t ∈ T, rayIdeal F H t at hdvd; rw [Ideal.dvd_iff_le] at hdvd
  have hp : w.asIdeal.IsPrime := w.isPrime
  have hex : ∃ t ∈ T, rayIdeal F H t ≤ w.asIdeal := by
    clear hvT; induction T using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Ideal.one_eq_top, top_le_iff] at hdvd; exact absurd hdvd hp.ne_top
    | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.mul_le.mp hdvd with h1 | h2
      · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
      · obtain ⟨t, ht, htle⟩ := ih h2; exact ⟨t, Finset.mem_insert_of_mem ht, htle⟩
  obtain ⟨t, ht, htle⟩ := hex
  have hle : t.asIdeal ≤ v.asIdeal := by rw [hw.1]; exact Ideal.map_le_iff_le_comap.mp htle
  exact hvT ((HeightOneSpectrum.ext (t.isMaximal.eq_of_le v.isPrime.ne_top hle)) ▸ ht)

omit [IsGalois F H] in
lemma ofCompletion_mem_smoothSIdeles (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (w : InfinitePlace H) (u : w.Completionˣ) :
    IdeleGroup.ofCompletion (𝓞 H) H w u ∈ smoothIdelesSubgroup F H S T :=
  ⟨GlobalNumberFields.mem_sIdeles_iff.2 fun _ _ ↦ by simp,
    mem_ideleCongrOneSubgroup_iff.mpr ⟨fun _ _ ↦ by simp, fun _ hw ↦ by simp [smoothingModulusT] at hw⟩⟩

omit [IsGalois F H] in
lemma ofAdicCompletion_mem_smoothSIdeles {S T : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hvT : v ∉ T)
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (u : (w.adicCompletion H)ˣ)
    (hu : v ∈ S ∨ u ∈ TauCeti.unitFiltration (w.adicCompletion H) 0) :
    IdeleGroup.ofAdicCompletion (𝓞 H) H w u ∈ smoothIdelesSubgroup F H S T := by
  refine ⟨GlobalNumberFields.mem_sIdeles_iff.2 fun w' hw'S ↦ ?_,
    mem_ideleCongrOneSubgroup_iff.mpr ⟨fun w' hw'T ↦ ?_, fun _ hw' ↦ by simp [smoothingModulusT] at hw'⟩⟩
  · rcases eq_or_ne w' w with rfl | hne
    · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
      rcases hu with hvS | hu0
      · exact absurd hvS ((HeightOneSpectrum.under_eq_iff_liesOver.mpr hw) ▸ hw'S)
      · exact (HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff w').mp hu0 |>.1
    · simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hne]
  · rcases eq_or_ne w' w with rfl | hne
    · exact absurd hw'T (not_dvd_smoothingModulusT_of_notMem F H hvT hw)
    · simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hne]

omit [IsGalois F H] in
lemma ideleFiniteCoord_of_mem_smoothSIdeles {S T : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hvS : v ∉ S)
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    {x : IdeleGroup (𝓞 H) H} (hx : x ∈ smoothIdelesSubgroup F H S T) :
    w.ideleFiniteCoord x ∈ TauCeti.unitFiltration (w.adicCompletion H) 0 := by
  have h1 : Valued.v (w.ideleFiniteCoord x : w.adicCompletion H) = 1 :=
    (GlobalNumberFields.mem_sIdeles_iff.mp hx.1) w (by rwa [HeightOneSpectrum.under_eq_iff_liesOver.mpr hw])
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
  exact ⟨h1, by simpa using (Valuation.map_sub _ _ _).trans (max_le h1.le (Valuation.map_one _).le)⟩

def smoothSIdelesToIdelesAux (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothIdelesRepAux F H S T ⟶ idelesRep F H :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (smoothIdelesSubgroup F H S T).subtype.toAdditive.toIntLinearMap fun _ _ ↦ rfl

def infLocalToSmooth (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    infiniteDecompositionUnitsRep (K := F) (L := H) v w ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w).subtype (smoothIdelesRepAux F H S T) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((IdeleGroup.ofCompletion (𝓞 H) H w).codRestrict _
      (ofCompletion_mem_smoothSIdeles F H S T w)).toAdditive.toIntLinearMap
    fun d u ↦ Additive.toMul.injective <| Subtype.ext <|
      congrArg Additive.toMul (Rep.hom_comm_apply (infiniteLocalUnitsToIdeles v w) d u)

def finLocalToSmooth (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {v : HeightOneSpectrum (𝓞 F)} (hvS : v ∈ S) (hvT : v ∉ T)
    (w : HeightOneSpectrum (𝓞 H)) [hw : w.asIdeal.LiesOver v.asIdeal] :
    decompositionUnitsRep (K := F) (L := H) v w ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (smoothIdelesRepAux F H S T) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((IdeleGroup.ofAdicCompletion (𝓞 H) H w).codRestrict _
      fun u ↦ ofAdicCompletion_mem_smoothSIdeles F H hvT hw u (Or.inl hvS)).toAdditive.toIntLinearMap
    fun d u ↦ Additive.toMul.injective <| Subtype.ext <|
      congrArg Additive.toMul (Rep.hom_comm_apply (localUnitsToIdeles v w) d u)

def finIntegralToSmooth (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {v : HeightOneSpectrum (𝓞 F)} (hvT : v ∉ T)
    (w : HeightOneSpectrum (𝓞 H)) [hw : w.asIdeal.LiesOver v.asIdeal] :
    decompositionIntegralUnitsRep (K := F) (L := H) v w ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (smoothIdelesRepAux F H S T) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (((IdeleGroup.ofAdicCompletion (𝓞 H) H w).comp (TauCeti.unitFiltration (w.adicCompletion H) 0).subtype).codRestrict _
      fun u ↦ ofAdicCompletion_mem_smoothSIdeles F H hvT hw u.1 (Or.inr u.2)).toAdditive.toIntLinearMap
    fun d u ↦ Additive.toMul.injective <| Subtype.ext <|
      congrArg Additive.toMul
        (Rep.hom_comm_apply (localUnitsToIdeles v w) d (Additive.ofMul u.toMul.1))

def idelesToInfSemilocal (v : InfinitePlace F) :
    idelesRep F H ⟶ GlobalNumberFields.infiniteSemilocalUnitsRep H v :=
  let fstAdele : AdeleRing (𝓞 H) H →+* InfiniteAdeleRing H :=
    RingHom.fst (InfiniteAdeleRing H) (FiniteAdeleRing (𝓞 H) H)
  let toInf := ((GlobalNumberFields.infiniteAdeleSemilocalHom H v).comp fstAdele).toMonoidHom
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Units.map toInf).toAdditive.toIntLinearMap
    fun σ x ↦ Additive.toMul.injective <| Units.ext <| by
      change ((Units.map toInf (σ • x.toMul) : (v.Completion ⊗[F] H)ˣ) : v.Completion ⊗[F] H) =
        ((Units.map (Algebra.TensorProduct.baseChangeAutHom v.Completion H σ : _ →* _)
          (Units.map toInf x.toMul) : (v.Completion ⊗[F] H)ˣ) : v.Completion ⊗[F] H)
      rw [Units.coe_map, Units.coe_map]
      change GlobalNumberFields.infiniteAdeleSemilocalHom H v
          ((σ • x.toMul : IdeleGroup (𝓞 H) H) : AdeleRing (𝓞 H) H).1 =
        Algebra.TensorProduct.baseChangeAutHom v.Completion H σ
          (GlobalNumberFields.infiniteAdeleSemilocalHom H v (x.toMul : AdeleRing (𝓞 H) H).1)
      rw [GlobalNumberFields.coe_idele_smul, GlobalNumberFields.adeleGaloisAction_apply,
        GlobalNumberFields.adeleEquiv_fst, ← GlobalNumberFields.infiniteAdeleGaloisAction_apply]
      have h := GlobalNumberFields.infiniteAdeleSemilocalEquiv_infiniteAdeleGaloisAction
        (K := F) (L := H) σ (x.toMul : AdeleRing (𝓞 H) H).1 v
      simpa only [GlobalNumberFields.infiniteAdeleSemilocalEquiv_apply] using h

omit [IsGalois F H] in
lemma coe_idelesToInfSemilocal_hom_apply (v : InfinitePlace F)
    (x : Additive (IdeleGroup (𝓞 H) H)) :
    ((Additive.toMul (α := (v.Completion ⊗[F] H)ˣ)
        ((idelesToInfSemilocal F H v).hom x) : (v.Completion ⊗[F] H)ˣ) :
        v.Completion ⊗[F] H) =
      GlobalNumberFields.infiniteAdeleSemilocalHom H v (x.toMul : AdeleRing (𝓞 H) H).1 := by
  let fstAdele : AdeleRing (𝓞 H) H →+* InfiniteAdeleRing H :=
    RingHom.fst (InfiniteAdeleRing H) (FiniteAdeleRing (𝓞 H) H)
  change ((Units.map ((GlobalNumberFields.infiniteAdeleSemilocalHom H v).comp fstAdele).toMonoidHom
      x.toMul : (v.Completion ⊗[F] H)ˣ) : v.Completion ⊗[F] H) = _
  rw [Units.coe_map]
  rfl

def idelesToFinSemilocal (v : HeightOneSpectrum (𝓞 F)) :
    idelesRep F H ⟶ semilocalUnitsRep H v :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((TauCeti.finiteIdeleSemilocalHom H v).comp (IdeleGroup.toFiniteIdele (𝓞 H) H)
      ).toAdditive.toIntLinearMap
    fun σ x ↦ congrArg Additive.ofMul <| (congrArg (TauCeti.finiteIdeleSemilocalHom H v)
      (GlobalNumberFields.toFiniteIdele_smul σ x.toMul)).trans
        (TauCeti.finiteIdeleSemilocalHom_map_finiteAdeleGaloisAction v σ _)

def smoothToInfUnits (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    Rep.res (MulAction.stabilizer (GalG F H) w).subtype (smoothIdelesRepAux F H S T) ⟶
      infiniteDecompositionUnitsRep (K := F) (L := H) v w :=
  (Rep.resFunctor _).map (smoothSIdelesToIdelesAux F H S T ≫ idelesToInfSemilocal F H v) ≫
    (Rep.resCoindHomEquiv (MulAction.stabilizer (GalG F H) w).subtype _ _).symm
      (GlobalNumberFields.infiniteSemilocalUnitsToCoind v w)

def smoothToFinUnits (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal] :
    Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (smoothIdelesRepAux F H S T) ⟶
      decompositionUnitsRep (K := F) (L := H) v w :=
  (Rep.resFunctor _).map (smoothSIdelesToIdelesAux F H S T ≫ idelesToFinSemilocal F H v) ≫
    (Rep.resCoindHomEquiv (MulAction.stabilizer (GalG F H) w.asIdeal).subtype _ _).symm
      (semilocalUnitsToCoind v w)

def smoothToFinIntegral (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {v : HeightOneSpectrum (𝓞 F)} (hvS : v ∉ S)
    (w : HeightOneSpectrum (𝓞 H)) [hw : w.asIdeal.LiesOver v.asIdeal] :
    Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (smoothIdelesRepAux F H S T) ⟶
      decompositionIntegralUnitsRep (K := F) (L := H) v w :=
  let φ := smoothToFinUnits F H S T v w
  have hmem (x : (smoothIdelesRepAux F H S T).V) :
      Additive.toMul (α := (w.adicCompletion H)ˣ) (φ.hom x) ∈
        TauCeti.unitFiltration (w.adicCompletion H) 0 := by
    have hval : Additive.toMul (α := (w.adicCompletion H)ˣ) (φ.hom x) = w.ideleFiniteCoord x.toMul.1 := by
      apply Units.ext
      change (Additive.toMul (α := (w.adicCompletion H)ˣ)
        (((semilocalUnitsToCoind v w).hom ((idelesToFinSemilocal F H v).hom
          ((smoothSIdelesToIdelesAux F H S T).hom x))).val 1) : w.adicCompletion H) = _
      erw [TauCeti.semilocalUnitsToCoind_apply]
      rw [map_one, AlgEquiv.one_apply]
      change v.adicCompletionSemilocalEquiv F (𝓞 H) H
        (TauCeti.finiteIdeleSemilocalHom H v (IdeleGroup.toFiniteIdele (𝓞 H) H x.toMul.1)) ⟨w, hw⟩ = _
      rw [TauCeti.semilocalEquiv_finiteIdeleSemilocalHom, IdeleGroup.coe_toFiniteIdele,
        ← HeightOneSpectrum.coe_ideleFiniteCoord]
    rw [hval]
    exact ideleFiniteCoord_of_mem_smoothSIdeles F H hvS hw x.toMul.2
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((AddMonoidHom.mk'
      (fun x ↦ Additive.ofMul
        (⟨Additive.toMul (α := (w.adicCompletion H)ˣ) (φ.hom x), hmem x⟩ :
          TauCeti.unitFiltration (w.adicCompletion H) 0))
      fun x y ↦ Additive.toMul.injective <| Subtype.ext <| by
        change Additive.toMul (α := (w.adicCompletion H)ˣ) (φ.hom (x + y)) =
          Additive.toMul (α := (w.adicCompletion H)ˣ) (φ.hom x) *
            Additive.toMul (α := (w.adicCompletion H)ˣ) (φ.hom y)
        exact congrArg (Additive.toMul (α := (w.adicCompletion H)ˣ)) (map_add φ.hom x y)).toIntLinearMap)
    fun d x ↦ Additive.toMul.injective <| Subtype.ext <| by
      exact congrArg (Additive.toMul (α := (w.adicCompletion H)ˣ)) (Rep.hom_comm_apply φ d x)

omit [NumberField F] [IsGalois F H] in
lemma ideleFiniteCoord_smul_ofCompletion (w : HeightOneSpectrum (𝓞 H)) (g : GalG F H)
    (w' : InfinitePlace H) (u : w'.Completionˣ) :
    w.ideleFiniteCoord (g • IdeleGroup.ofCompletion (𝓞 H) H w' u) = 1 := by
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, GlobalNumberFields.coe_idele_smul,
    GlobalNumberFields.adeleGaloisAction_apply, GlobalNumberFields.adeleEquiv_snd]
  have h1 : (IdeleGroup.ofCompletion (𝓞 H) H w' u : AdeleRing (𝓞 H) H).2 = 1 := by
    rw [← IdeleGroup.coe_toFiniteIdele, IdeleGroup.toFiniteIdele_ofCompletion, Units.val_one]
  rw [h1, map_one]
  rfl

omit [NumberField F] [IsGalois F H] in
lemma ideleInfiniteCoord_smul_ofAdicCompletion (w : InfinitePlace H) (g : GalG F H)
    (w' : HeightOneSpectrum (𝓞 H)) (u : (w'.adicCompletion H)ˣ) :
    w.ideleInfiniteCoord (g • IdeleGroup.ofAdicCompletion (𝓞 H) H w' u) = 1 := by
  have h := GlobalNumberFields.units_map_fst_idele_smul g (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u)
  have h1 : Units.map (MonoidHom.fst (InfiniteAdeleRing H) (FiniteAdeleRing (𝓞 H) H))
      (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u) = 1 := by
    ext; simp
  rw [h1, map_one] at h
  have h2 := congrArg (fun z : (InfiniteAdeleRing H)ˣ ↦ (z : InfiniteAdeleRing H) w) h
  rw [Units.val_one, Pi.one_apply] at h2
  apply Units.ext
  rw [InfinitePlace.coe_ideleInfiniteCoord]
  exact h2

omit [IsGalois F H] in
lemma ideleFiniteCoord_smul_ofAdicCompletion_eq_one
    {v v' : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 H)) [hw : w.asIdeal.LiesOver v.asIdeal]
    (w' : HeightOneSpectrum (𝓞 H)) [hw' : w'.asIdeal.LiesOver v'.asIdeal]
    (g : GalG F H) (hne : w.asIdeal ≠ g • w'.asIdeal) (u : (w'.adicCompletion H)ˣ) :
    w.ideleFiniteCoord (g • IdeleGroup.ofAdicCompletion (𝓞 H) H w' u) = 1 := by
  apply Units.ext
  by_cases hv : v = v'
  · subst hv
    let w₀ := (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v).symm
      (g⁻¹ • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v ⟨w, hw⟩)
    have hsmul : w.asIdeal = g • w₀.1.asIdeal := by
      simp [w₀, HeightOneSpectrum.liesOverEquivPrimesOver_symm_apply,
        TauCeti.coe_smul_primesOver_ringOfIntegers, HeightOneSpectrum.liesOverEquivPrimesOver_apply]
    have hw₀ne : w₀.1 ≠ w' := by
      intro heq; apply hne; rw [hsmul, heq]
    have hmap : Algebra.TensorProduct.map (AlgHom.id (v.adicCompletion F) (v.adicCompletion F))
        (g : H →ₐ[F] H) (TauCeti.finiteIdeleSemilocalHom H v
          (IdeleGroup.toFiniteIdele (𝓞 H) H (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u))) =
        Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion F) H g
          (TauCeti.finiteIdeleSemilocalHom H v
            (IdeleGroup.toFiniteIdele (𝓞 H) H (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u))) := by
      induction (TauCeti.finiteIdeleSemilocalHom H v
          (IdeleGroup.toFiniteIdele (𝓞 H) H (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u)) :
          v.adicCompletion F ⊗[F] H) using TensorProduct.inductionOn with
      | tmul a x => simp
      | add y z hy hz => rw [map_add, map_add, hy, hz]
    have hval := congrFun (TauCeti.semilocalEquiv_finiteAdeleSemilocalHom (v := v)
      (GlobalNumberFields.finiteAdeleEquiv H H g.toRingEquiv
        (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u : AdeleRing (𝓞 H) H).2)) ⟨w, hw⟩
    rw [TauCeti.finiteAdeleSemilocalHom_finiteAdeleEquiv, ← IdeleGroup.coe_toFiniteIdele,
      ← TauCeti.coe_finiteIdeleSemilocalHom, hmap,
      TauCeti.semilocalEquiv_baseChangeAutHom g hsmul,
      TauCeti.semilocalEquiv_finiteIdeleSemilocalHom,
      IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord,
      HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w₀.1 hw₀ne,
      Units.val_one, map_one] at hval
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, GlobalNumberFields.coe_idele_smul,
      GlobalNumberFields.adeleGaloisAction_apply, GlobalNumberFields.adeleEquiv_snd]
    exact hval.symm
  · have h1 : TauCeti.finiteIdeleSemilocalHom H v
        (IdeleGroup.toFiniteIdele (𝓞 H) H (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u)) = 1 := by
      apply Units.ext; apply (v.adicCompletionSemilocalEquiv F (𝓞 H) H).injective; funext p
      rw [Units.val_one, map_one, Pi.one_apply, TauCeti.semilocalEquiv_finiteIdeleSemilocalHom,
        IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
      have hpne : p.1 ≠ w' := fun heq ↦ hv (liesOver_under_eq F H (heq ▸ p.2) hw')
      simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne p.1 hpne]
    have h2 : (idelesToFinSemilocal F H v).hom
        (Additive.ofMul (g • IdeleGroup.ofAdicCompletion (𝓞 H) H w' u)) = 0 := by
      have hc := Rep.hom_comm_apply (idelesToFinSemilocal F H v) g
        (Additive.ofMul (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u))
      have h0 : (idelesToFinSemilocal F H v).hom
          (Additive.ofMul (IdeleGroup.ofAdicCompletion (𝓞 H) H w' u)) = 0 :=
        congrArg Additive.ofMul h1
      change (idelesToFinSemilocal F H v).hom
        (Additive.ofMul (g • IdeleGroup.ofAdicCompletion (𝓞 H) H w' u)) = _ at hc
      rw [hc, h0, map_zero]
    have h3 := congrFun (congrArg (fun z : semilocalUnitsRep H v ↦
      v.adicCompletionSemilocalEquiv F (𝓞 H) H
        ((Additive.toMul (α := (v.adicCompletion F ⊗[F] H)ˣ) z : (v.adicCompletion F ⊗[F] H)ˣ) :
          v.adicCompletion F ⊗[F] H)) h2) ⟨w, hw⟩
    change v.adicCompletionSemilocalEquiv F (𝓞 H) H
      (TauCeti.finiteIdeleSemilocalHom H v (IdeleGroup.toFiniteIdele (𝓞 H) H
        (g • IdeleGroup.ofAdicCompletion (𝓞 H) H w' u))) ⟨w, hw⟩ =
      v.adicCompletionSemilocalEquiv F (𝓞 H) H (1 : (v.adicCompletion F ⊗[F] H)ˣ) ⟨w, hw⟩ at h3
    rw [TauCeti.semilocalEquiv_finiteIdeleSemilocalHom, IdeleGroup.coe_toFiniteIdele,
      ← HeightOneSpectrum.coe_ideleFiniteCoord, Units.val_one, map_one, Pi.one_apply] at h3
    exact h3

omit [IsGalois F H] in
lemma ideleInfiniteCoord_smul_ofCompletion_eq_one
    {v v' : InfinitePlace F} (w : InfinitePlace H) [hw : w.LiesOver v]
    (w' : InfinitePlace H) [hw' : w'.LiesOver v']
    (g : GalG F H) (hne : w ≠ g • w') (u : w'.Completionˣ) :
    w.ideleInfiniteCoord (g • IdeleGroup.ofCompletion (𝓞 H) H w' u) = 1 := by
  apply Units.ext
  have hw_eq : (w.ideleInfiniteCoord (g • IdeleGroup.ofCompletion (𝓞 H) H w' u) : w.Completion) =
      GlobalNumberFields.infiniteSemilocalEquiv H v
        ((Additive.toMul (α := (v.Completion ⊗[F] H)ˣ) ((idelesToInfSemilocal F H v).hom
          (Additive.ofMul (g • IdeleGroup.ofCompletion (𝓞 H) H w' u))) : (v.Completion ⊗[F] H)ˣ) :
            v.Completion ⊗[F] H)
        ⟨w, hw⟩ := by
    erw [coe_idelesToInfSemilocal_hom_apply]
    rw [GlobalNumberFields.infiniteSemilocalEquiv_infiniteAdeleSemilocalHom]
    exact InfinitePlace.coe_ideleInfiniteCoord w _
  rw [hw_eq]
  have hc := Rep.hom_comm_apply (idelesToInfSemilocal F H v) g
    (Additive.ofMul (IdeleGroup.ofCompletion (𝓞 H) H w' u))
  change (idelesToInfSemilocal F H v).hom
    (Additive.ofMul (g • IdeleGroup.ofCompletion (𝓞 H) H w' u)) = _ at hc
  rw [hc]
  by_cases hv : v = v'
  · subst hv
    have hw₀_lies : (g⁻¹ • w).LiesOver v := by
      have : (g⁻¹ • w).comap (algebraMap F H) = v := by
        ext x; change (g⁻¹ • w) (algebraMap F H x) = v x
        rw [← InfinitePlace.LiesOver.comap_eq w v]; simp
      exact ⟨by ext x; exact congrArg (fun u : InfinitePlace F ↦ u x) this⟩
    have hsmul : w = g • (g⁻¹ • w) := (smul_inv_smul g w).symm
    have hw₀ne : g⁻¹ • w ≠ w' := fun heq ↦ hne (by rw [hsmul, heq])
    change GlobalNumberFields.infiniteSemilocalEquiv H v
      (Algebra.TensorProduct.baseChangeAutHom v.Completion H g
        ((Additive.toMul (α := (v.Completion ⊗[F] H)ˣ) ((idelesToInfSemilocal F H v).hom
          (Additive.ofMul (IdeleGroup.ofCompletion (𝓞 H) H w' u))) : (v.Completion ⊗[F] H)ˣ) :
            v.Completion ⊗[F] H))
      ⟨w, hw⟩ = 1
    rw [GlobalNumberFields.infiniteSemilocalEquiv_baseChangeAutHom (w := ⟨g⁻¹ • w, hw₀_lies⟩)
      (w' := ⟨w, hw⟩) g hsmul]
    have h1 : (GlobalNumberFields.infiniteSemilocalEquiv H v
        ((Additive.toMul (α := (v.Completion ⊗[F] H)ˣ) ((idelesToInfSemilocal F H v).hom
          (Additive.ofMul (IdeleGroup.ofCompletion (𝓞 H) H w' u))) : (v.Completion ⊗[F] H)ˣ) :
            v.Completion ⊗[F] H)
        ⟨g⁻¹ • w, hw₀_lies⟩) = 1 := by
      erw [coe_idelesToInfSemilocal_hom_apply]
      rw [GlobalNumberFields.infiniteSemilocalEquiv_infiniteAdeleSemilocalHom]
      exact (InfinitePlace.coe_ideleInfiniteCoord (g⁻¹ • w) _).symm.trans
        (congrArg Units.val (InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne (g⁻¹ • w) hw₀ne u))
    rw [h1, map_one]
  · have h1 : Additive.toMul (α := (v.Completion ⊗[F] H)ˣ) ((idelesToInfSemilocal F H v).hom
        (Additive.ofMul (IdeleGroup.ofCompletion (𝓞 H) H w' u))) = 1 := by
      apply Units.ext; apply (GlobalNumberFields.infiniteSemilocalEquiv H v).injective; funext p
      rw [Units.val_one, map_one, Pi.one_apply]
      erw [coe_idelesToInfSemilocal_hom_apply]
      rw [GlobalNumberFields.infiniteSemilocalEquiv_infiniteAdeleSemilocalHom]
      have hpne : p.1 ≠ w' := fun heq ↦ hv <| by
        have hp1 := InfinitePlace.LiesOver.comap_eq p.1 v
        have hw1 := InfinitePlace.LiesOver.comap_eq w' v'
        rw [← hp1, ← hw1, heq]
      exact (InfinitePlace.coe_ideleInfiniteCoord p.1 _).symm.trans
        (congrArg Units.val (InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne p.1 hpne u))
    have h0 : (idelesToInfSemilocal F H v).hom
        (Additive.ofMul (IdeleGroup.ofCompletion (𝓞 H) H w' u)) = 0 :=
      congrArg Additive.ofMul h1
    rw [h0, map_zero]
    have ht : (Additive.toMul (α := (v.Completion ⊗[F] H)ˣ) (0 : Additive (v.Completion ⊗[F] H)ˣ)) = 1 :=
      toMul_zero
    erw [ht]; rw [Units.val_one, map_one, Pi.one_apply, Units.val_one]

end Lib.BrumerStark.RitterWeiss
