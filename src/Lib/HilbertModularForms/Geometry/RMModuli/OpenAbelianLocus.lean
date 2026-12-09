module

public import Lib.General.Geometry.GaloisCovers
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity
import TauCeti.AlgebraicGeometry.Normalization.Normal

/-!
# Separated theta closures, open abelian locus `U_ab`, normalization `U_ab^{norm}`, and `Θ₀`

Following Audit A Blockers 2 & 4, this file strictly separates the two projective closures:
1. The **level-torsion closure** `X_𝒫(m, ζ)^{level} ⊆ ∏_{ω ∈ L} ℙ^T` (using all level-torsion
   theta coordinates `θ_j(ω)`), required for `FlatClosure.IsCutOutAt`.
2. The **theta-null closure** `X_𝒫(m, ζ) ⊆ ℙ^T` (using only `θ_j(0)` at `ω = 0`).

Over `X_𝒫(m, ζ)^{level}`, we define the explicit Zariski-open subscheme `U_ab` cut out by the
non-CM `peakChartsOpen` (`RMHasPeakCharts`) intersected with the open smooth-fiber locus, normalize
it via `TauCeti/AlgebraicGeometry/Normalization/` to `U_ab^{norm}`, package the universal RM
abelian scheme `A → U_ab^{norm}` with its `𝓞_F`-endomorphism rigidity (from
`TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity`), and construct the theta-null projection
`Θ₀ : U_ab^{norm} → X_𝒫(m, ζ)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Limits Over NumberField
open TauCeti.AlgebraicGeometry New New.Variety New.LineBundle New.ProjSpace
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.RMModuli

/-! ### Explicit Zariski-open peak-charts locus (CM-free) -/

/-- The Zariski-open subscheme of `S` where the coordinate line bundles `c (ι l)` satisfy the
largest-theta-constant peak-charts covering pattern (non-CM analogue of
`New.Variety.ThetaNull.HasPeakCharts`). -/
def peakChartsOpen {S : Scheme.{0}} {L T : Type} [AddCommGroup T] [Fintype T]
    (ι : T → L) (c : L → LineBundle S T) : S.Opens :=
  ⨅ s : T, ⨆ o : T, ⨅ l : T, ⨅ k : T,
    ⨅ (_ : l + k = o ∨ l + k = -o ∨ l + k = s - o), (c (ι l)).opens k

/-- Pointwise predicate matching `peakChartsOpen`: at `t : Spec A ⟶ S`, every `s ∈ T` has a
peak index `o ∈ T` placing `t` in chart `k` of `c (ι l)` whenever `l + k ∈ {o, -o, s - o}`. -/
def RMHasPeakCharts {S : Scheme.{0}} {L T : Type} [AddCommGroup T]
    (ι : T → L) (c : L → LineBundle S T) {A : CommRingCat.{0}} (t : Spec A ⟶ S) : Prop :=
  ∀ s : T, ∃ o : T, ∀ l k : T,
    (l + k = o ∨ l + k = -o ∨ l + k = s - o) → LandsIn t ((c (ι l)).opens k)

/-! ### Separated level-torsion closure and theta-null closure (Audit A Blocker 2) -/

/-- Level-torsion projective closure `X_𝒫(m, ζ)^{level} ⊆ ∏_{ω ∈ L} (ℙ^T ×_ℤ S)` of a family of
complex level-torsion theta tuples. -/
abbrev LevelThetaClosure {S : Scheme.{0}} {b : Spec (CommRingCat.of ℂ) ⟶ S}
    {L T B : Type} [Finite L]
    (levelPts : (ω : L) → B →
      (Over.mk b ⟶ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S))) : Type 1 :=
  ReducedClosure levelPts

/-- Separate theta-null projective closure `X_𝒫(m, ζ) ⊆ ℙ^T ×_ℤ S` of the `ω = 0` theta-null
tuples alone (explicitly distinct from `LevelThetaClosure`). -/
abbrev ThetaNullClosure {S : Scheme.{0}} {b : Spec (CommRingCat.of ℂ) ⟶ S}
    {T B : Type}
    (nullPts : Unit → B →
      (Over.mk b ⟶ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S))) : Type 1 :=
  ReducedClosure nullPts

/-- The coordinate line bundle `c_ω` on `LevelThetaClosure`, pulled back from the `ω`-th factor
`ProjSpace T`. -/
def levelCoordBundle {S : Scheme.{0}} {b : Spec (CommRingCat.of ℂ) ⟶ S}
    {L T B : Type} [Finite L]
    {levelPts : (ω : L) → B →
      (Over.mk b ⟶ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S))}
    (C : LevelThetaClosure levelPts) (ω : L) : LineBundle C.scheme.left T :=
  ((hyperplaneBundle T).pull prod.fst).pull (C.proj ω).left

/-- The explicit Zariski-open abelian locus `U_ab ⊆ X_𝒫(m, ζ)^{level}` obtained by intersecting
`peakChartsOpen` with a Zariski-open smooth-fiber locus `smoothOpen`. -/
def openAbelianLocus {S : Scheme.{0}} {b : Spec (CommRingCat.of ℂ) ⟶ S}
    {L T B : Type} [Finite L] [AddCommGroup T] [Fintype T]
    {levelPts : (ω : L) → B →
      (Over.mk b ⟶ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S))}
    (C : LevelThetaClosure levelPts) (ι : T → L)
    (smoothOpen : C.scheme.left.Opens) : C.scheme.left.Opens :=
  peakChartsOpen ι (levelCoordBundle C) ⊓ smoothOpen

/-- The open subscheme `U_ab` as a scheme. -/
abbrev openAbelianScheme {S : Scheme.{0}} {b : Spec (CommRingCat.of ℂ) ⟶ S}
    {L T B : Type} [Finite L] [AddCommGroup T] [Fintype T]
    {levelPts : (ω : L) → B →
      (Over.mk b ⟶ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S))}
    (C : LevelThetaClosure levelPts) (ι : T → L)
    (smoothOpen : C.scheme.left.Opens) : Scheme.{0} :=
  (openAbelianLocus C ι smoothOpen).toScheme

/-- Normalization `U_ab^{norm}` of `U_ab` in its smooth generic open `j_gen : U_gen ⟶ U_ab`
via `Mathlib.AlgebraicGeometry.Normalization` / `TauCeti.AlgebraicGeometry.Normalization`. -/
abbrev openAbelianNorm {U_gen U_ab : Scheme.{0}} (j_gen : U_gen ⟶ U_ab)
    [QuasiCompact j_gen] [QuasiSeparated j_gen] : Scheme.{0} :=
  j_gen.normalization

/-! ### Universal RM abelian scheme with `𝓞_F`-endomorphism structure and `Θ₀` -/

/-- A real-multiplication ring action `𝓞_F → End_U(A)` on an abelian scheme `A → U`. -/
structure RMAction (F : Type*) [Field F] [NumberField F] {U : Scheme.{0}}
    (A : AbelianScheme U) where
  /-- Action of `a ∈ 𝓞_F` as an endomorphism of `A` over `U`. -/
  act : 𝓞 F → (A ⟶ A)
  /-- `1 ∈ 𝓞_F` acts as the identity. -/
  act_one : act 1 = 𝟙 A
  /-- Multiplicativity: `(a * b) • x = a • (b • x)`. -/
  act_mul : ∀ a b : 𝓞 F, act (a * b) = act b ≫ act a
  /-- Additivity on the group object `A.toOver`. -/
  act_add : ∀ a b : 𝓞 F,
    AbelianScheme.toOverHom (act (a + b)) =
      CartesianMonoidalCategory.lift (AbelianScheme.toOverHom (act a))
        (AbelianScheme.toOverHom (act b)) ≫ MonObj.mul (X := A.toOver)

/-- A universal RM abelian scheme `A → U` equipped with an `𝓞_F`-action and a theta-null
projection `Θ₀ : U ⟶ X_0` into the separated theta-null closure. -/
structure RMUniversalFamily (F : Type*) [Field F] [NumberField F]
    (U X0 : Scheme.{0}) where
  /-- The universal abelian scheme `A → U`. -/
  abelian : AbelianScheme U
  /-- Real-multiplication action of `𝓞_F` on `A`. -/
  rmAction : RMAction F abelian
  /-- The theta-null projection `Θ₀ : U ⟶ X_0` to the separated theta-null closure. -/
  thetaNullProj : U ⟶ X0

/-! ### Core geometric and rigidity theorems -/

/-- Membership characterization of `peakChartsOpen`: a point `x : S` lies in `peakChartsOpen` iff
for every `s ∈ T` there is `o ∈ T` with `x ∈ (c (ι l)).opens k` whenever `l + k ∈ {o, -o, s - o}`. -/
theorem mem_peakChartsOpen_iff {S : Scheme.{0}} {L T : Type} [AddCommGroup T] [Fintype T]
    (ι : T → L) (c : L → LineBundle S T) (x : S) :
    x ∈ peakChartsOpen ι c ↔
      ∀ s : T, ∃ o : T, ∀ l k : T,
        (l + k = o ∨ l + k = -o ∨ l + k = s - o) → x ∈ (c (ι l)).opens k := by
  simp only [peakChartsOpen, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf,
    TopologicalSpace.Opens.coe_iSup, Set.mem_iInter, Set.mem_iUnion]
  refine forall_congr' fun s ↦ exists_congr fun o ↦ forall₂_congr fun l k ↦ ?_
  by_cases h : l + k = o ∨ l + k = -o ∨ l + k = s - o <;> simp [h]

/-- For a local-ring point `t : Spec A ⟶ S`, landing in `peakChartsOpen` is equivalent to
`RMHasPeakCharts`. -/
theorem landsIn_peakChartsOpen_iff {S : Scheme.{0}} {L T : Type} [AddCommGroup T] [Fintype T]
    (ι : T → L) (c : L → LineBundle S T) {A : CommRingCat.{0}} [IsLocalRing A]
    (t : Spec A ⟶ S) :
    LandsIn t (peakChartsOpen ι c) ↔ RMHasPeakCharts ι c t := by
  simp only [RMHasPeakCharts, landsIn_iff_mem, mem_peakChartsOpen_iff]

/-- The open abelian locus `U_ab` is contained in `peakChartsOpen`. -/
theorem openAbelianLocus_le_peakCharts {S : Scheme.{0}} {b : Spec (CommRingCat.of ℂ) ⟶ S}
    {L T B : Type} [Finite L] [AddCommGroup T] [Fintype T]
    {levelPts : (ω : L) → B →
      (Over.mk b ⟶ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S))}
    (C : LevelThetaClosure levelPts) (ι : T → L)
    (smoothOpen : C.scheme.left.Opens) :
    openAbelianLocus C ι smoothOpen ≤ peakChartsOpen ι (levelCoordBundle C) :=
  inf_le_left

/-- The normalization `U_ab^{norm}` of `U_ab` in an affine locally Noetherian normal open
`U_gen ⟶ U_ab` is a normal scheme. -/
theorem isNormalScheme_openAbelianNorm {U_gen U_ab : Scheme.{0}} (j_gen : U_gen ⟶ U_ab)
    [IsAffineHom j_gen] [IsLocallyNoetherian U_gen] [IsNormalScheme U_gen] :
    IsNormalScheme (openAbelianNorm j_gen) :=
  inferInstance

/-- Closed-graph `𝓞_F`-endomorphism rigidity: over a preconnected reduced base `U` (such as each
connected component of `U_ab^{norm}`), two `𝓞_F`-actions on an abelian scheme `A → U` that agree
on a single field-valued fiber `x : Spec K ⟶ U` are identical globally. -/
theorem rmAction_eq_of_fiber_eq {F : Type*} [Field F] [NumberField F]
    {U : Scheme.{0}} [IsReduced U] [PreconnectedSpace U]
    (A : AbelianScheme U) (ι₁ ι₂ : RMAction F A)
    {K : Type} [Field K] (x : Spec (CommRingCat.of K) ⟶ U)
    (h : ∀ a : 𝓞 F,
      (AbelianScheme.baseChangeFunctor x).map (ι₁.act a) =
        (AbelianScheme.baseChangeFunctor x).map (ι₂.act a)) :
    ι₁ = ι₂ := by
  cases ι₁
  cases ι₂
  congr
  funext a
  exact AbelianScheme.injective_baseChange_map_of_field x (h a)

/-- Existence of the theta-null projection `Θ₀ : X_𝒫(m, ζ)^{level} ⟶ X_𝒫(m, ζ)` from the
level-torsion closure to the separated theta-null closure, compatible with the `ω = 0` factor
projection on the dense complex locus. -/
theorem exists_thetaNullProjection {S : Scheme.{0}} {b : Spec (CommRingCat.of ℂ) ⟶ S}
    {L T B : Type} [Finite L] (ω0 : L)
    {levelPts : (ω : L) → B →
      (Over.mk b ⟶ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S))}
    (C : LevelThetaClosure levelPts)
    (C0 : ThetaNullClosure (fun (_ : Unit) a ↦ levelPts ω0 a)) :
    ∃ Θ₀ : C.scheme ⟶ C0.scheme,
      Θ₀ ≫ C0.proj () = C.proj ω0 ∧ ∀ a : B, C.point a ≫ Θ₀ = C0.point a := by
  obtain ⟨Θ₀, h_proj, h_pt⟩ :=
    C0.exists_lift id (fun _ : Unit ↦ C.proj ω0) (fun a _ ↦ C.point_comp_proj a ω0)
  exact ⟨Θ₀, h_proj (), h_pt⟩

private lemma coordSection_self {T : Type} (i : T) :
    ProjSpace.coordSection i i = 1 := by
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  change Localization.mk (MvPolynomial.X i ^ 1) ⟨MvPolynomial.X i ^ 1, _⟩ =
    Localization.mk (1 : MvPolynomial T ℤ) 1
  exact Localization.mk_eq_mk_iff.2 (Localization.r_of_eq (by simp))

open scoped TensorProduct in
private lemma isClosedImmersion_mapDesc_projSpace {T : Type} (i j : T) :
    IsClosedImmersion (pullback.mapDesc
      ((ProjSpace.hyperplaneBundle T).opens i).ι
      ((ProjSpace.hyperplaneBundle T).opens j).ι
      (specZIsTerminal.from (ProjSpace T))) := by
  let U (k : T) : (ProjSpace T).Opens := (ProjSpace.hyperplaneBundle T).opens k
  have hUi (k : T) : IsAffineOpen (U k) := ProjSpace.isAffineOpen_chart k
  let s := ProjSpace.coordSection i j
  have hV_eq : (ProjSpace T).basicOpen s = U i ⊓ U j := by
    refine le_antisymm (le_inf ((ProjSpace T).basicOpen_le s) fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hxi : LandsIn ((ProjSpace T).fromSpecStalk x) (U i) :=
        PointFn.landsIn_fromSpecStalk ((ProjSpace T).basicOpen_le s hx)
      have hxV : LandsIn ((ProjSpace T).fromSpecStalk x) ((ProjSpace T).basicOpen s) :=
        PointFn.landsIn_fromSpecStalk hx
      simpa using landsIn_iff_mem.1 ((ProjSpace.landsIn_chart_iff_isUnit hxi).2
        ((PointFn.landsIn_basicOpen hxi s).1 hxV))
    · have hxi : LandsIn ((ProjSpace T).fromSpecStalk x) (U i) :=
        PointFn.landsIn_fromSpecStalk hx.1
      have hxj : LandsIn ((ProjSpace T).fromSpecStalk x) (U j) :=
        PointFn.landsIn_fromSpecStalk hx.2
      have hmem := landsIn_iff_mem.1 ((PointFn.landsIn_basicOpen hxi s).2
        ((ProjSpace.landsIn_chart_iff_isUnit hxi).1 hxj))
      rwa [Scheme.fromSpecStalk_closedPoint] at hmem
  have hiV : (ProjSpace T).basicOpen s ≤ U i := (ProjSpace T).basicOpen_le s
  have hjV : (ProjSpace T).basicOpen s ≤ U j := hV_eq ▸ inf_le_right
  have hV : IsAffineOpen ((ProjSpace T).basicOpen s) := (hUi i).basicOpen s
  have hc_lift (c : Limits.PullbackCone (U i).ι (U j).ι) :
      ∃ l : c.pt ⟶ ((ProjSpace T).basicOpen s).toScheme,
        l ≫ ((ProjSpace T).basicOpen s).ι = c.fst ≫ (U i).ι :=
    LandsIn.exists_lift (by
      rw [hV_eq, landsIn_inf]
      exact ⟨landsIn_comp_incl, by rw [c.condition]; exact landsIn_comp_incl⟩)
  have h_pb : IsPullback ((ProjSpace T).homOfLE hiV) ((ProjSpace T).homOfLE hjV)
      (U i).ι (U j).ι := by
    refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk
      ((ProjSpace T).homOfLE_ι hiV |>.trans ((ProjSpace T).homOfLE_ι hjV).symm)
      (fun c ↦ (hc_lift c).choose)
      (fun c ↦ by
        rw [← cancel_mono (U i).ι, Category.assoc, Scheme.homOfLE_ι, (hc_lift c).choose_spec])
      (fun c ↦ by
        rw [← cancel_mono (U j).ι, Category.assoc, Scheme.homOfLE_ι, (hc_lift c).choose_spec,
          c.condition])
      (fun c m hm _ ↦ by
        rw [← cancel_mono ((ProjSpace T).basicOpen s).ι, (hc_lift c).choose_spec, ← hm,
          Category.assoc, Scheme.homOfLE_ι]))
  let res_i := (ProjSpace T).presheaf.map (homOfLE hiV).op
  let res_j := (ProjSpace T).presheaf.map (homOfLE hjV).op
  let ai : Γ(ProjSpace T, U i) →ₐ[ℤ] Γ(ProjSpace T, (ProjSpace T).basicOpen s) :=
    { toRingHom := res_i.hom, commutes' := fun n ↦ by simp }
  let aj : Γ(ProjSpace T, U j) →ₐ[ℤ] Γ(ProjSpace T, (ProjSpace T).basicOpen s) :=
    { toRingHom := res_j.hom, commutes' := fun n ↦ by simp }
  let F : Γ(ProjSpace T, U i) ⊗[ℤ] Γ(ProjSpace T, U j) →+*
      Γ(ProjSpace T, (ProjSpace T).basicOpen s) :=
    (Algebra.TensorProduct.lift ai aj fun _ _ ↦ .all _ _).toRingHom
  have hF_surj : Function.Surjective F := by
    have h_inv : res_i.hom s * res_j.hom (ProjSpace.coordSection j i) = 1 := by
      have hmul := ProjSpace.map_coordSection_mul i j i hiV hjV
      rw [coordSection_self, map_one] at hmul
      exact hmul
    intro z
    have h_surj : ∃ a : Γ(ProjSpace T, U i), ∃ n : ℕ, z * res_i.hom s ^ n = res_i.hom a := by
      let _ := ((ProjSpace T).presheaf.map (homOfLE ((ProjSpace T).basicOpen_le s)).op).hom.toAlgebra
      have h_loc : IsLocalization.Away s Γ(ProjSpace T, (ProjSpace T).basicOpen s) :=
        (hUi i).isLocalization_basicOpen s
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hza⟩ :=
        @IsLocalization.surj _ _ (Submonoid.powers s) _ _ _ h_loc z
      dsimp only at hza
      rw [RingHom.algebraMap_toAlgebra, map_pow] at hza
      exact ⟨a, n, hza⟩
    obtain ⟨a', n, hza'⟩ := h_surj
    let s_ji : Γ(ProjSpace T, U j) := ProjSpace.coordSection j i
    refine ⟨a' ⊗ₜ[ℤ] (s_ji ^ n), ?_⟩
    calc
      F (a' ⊗ₜ[ℤ] (s_ji ^ n)) = res_i.hom a' * res_j.hom s_ji ^ n := by
        dsimp only [F]
        simp [ai, aj]
      _ = z * (res_i.hom s * res_j.hom s_ji) ^ n := by
        rw [← hza', mul_pow, mul_assoc]
      _ = z := by rw [h_inv, one_pow, mul_one]
  let φi := Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of ℤ) Γ(ProjSpace T, U i)))
  let φj := Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of ℤ) Γ(ProjSpace T, U j)))
  let e_iso := asIso (Limits.pullback.map
    ((U i).ι ≫ specZIsTerminal.from (ProjSpace T))
    ((U j).ι ≫ specZIsTerminal.from (ProjSpace T)) φi φj
    (hUi i).isoSpec.hom (hUi j).isoSpec.hom (𝟙 _)
    (specZIsTerminal.hom_ext _ _) (specZIsTerminal.hom_ext _ _))
  let e₁ := h_pb.isoPullback.symm ≪≫ hV.isoSpec
  let e₂ := e_iso ≪≫ pullbackSpecIso (CommRingCat.of ℤ) Γ(ProjSpace T, U i) Γ(ProjSpace T, U j)
  have h_eq : e₁.inv ≫
      Limits.pullback.mapDesc (U i).ι (U j).ι (specZIsTerminal.from (ProjSpace T)) ≫
      e₂.hom = Spec.map (CommRingCat.ofHom F) := by
    dsimp only [e₁, e₂, e_iso]
    rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv]
    apply Limits.pullback.hom_ext
    · simp only [φi, φj, Iso.trans_inv, Iso.symm_inv, Category.assoc, asIso_hom,
        Limits.pullback.map, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
        IsPullback.isoPullback_hom_fst_assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [← cancel_epi hV.isoSpec.hom, hV.isoSpec.hom_inv_id_assoc]
      simp only [IsAffineOpen.isoSpec_hom, Category.id_comp]
      rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map ((ProjSpace T).basicOpen s) (U i) hiV]
      congr 2
      ext x
      simp [F, ai, res_i]
    · simp only [φi, φj, Iso.trans_inv, Iso.symm_inv, Category.assoc, asIso_hom,
        Limits.pullback.map, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
        IsPullback.isoPullback_hom_snd_assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [← cancel_epi hV.isoSpec.hom, hV.isoSpec.hom_inv_id_assoc]
      simp only [IsAffineOpen.isoSpec_hom, Category.id_comp]
      rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map ((ProjSpace T).basicOpen s) (U j) hjV]
      congr 2
      ext x
      simp [F, aj, res_j]
  have h_cl : IsClosedImmersion (e₁.inv ≫
      Limits.pullback.mapDesc (U i).ι (U j).ι (specZIsTerminal.from (ProjSpace T)) ≫
      e₂.hom) := by
    rw [h_eq]
    exact IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom F) hF_surj
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₁.inv,
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₂.hom] at h_cl
  exact h_cl

private lemma isSeparated_projSpace (T : Type) :
    IsSeparated (specZIsTerminal.from (ProjSpace T)) := by
  let X : Scheme.{0} := ProjSpace T
  let f := specZIsTerminal.from X
  let U (i : T) : X.Opens := (ProjSpace.hyperplaneBundle T).opens i
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U (ProjSpace.hyperplaneBundle T).isOpenCover
  refine ⟨IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 f f) ?_⟩
  rintro ⟨i, j⟩
  have h := pullback_map_diagonal_isPullback (𝒰.f i) (𝒰.f j) f
  change IsClosedImmersion (Limits.pullback.snd (Limits.pullback.diagonal f)
    (Limits.pullback.map (𝒰.f i ≫ f) (𝒰.f j ≫ f) f f (𝒰.f i) (𝒰.f j) (𝟙 _)
      (by simp) (by simp)))
  rw [← h.isoPullback_inv_snd, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
  exact isClosedImmersion_mapDesc_projSpace i j

/-- Induced theta-null projection `Θ₀ : U_ab^{norm} ⟶ X_𝒫(m, ζ)` composed with normalization and
open immersion, unique on any dense family of complex points. -/
theorem thetaNullProjection_unique_of_separating {S : Scheme.{0}}
    {b : Spec (CommRingCat.of ℂ) ⟶ S} {T B : Type}
    {nullPts : Unit → B → (Over.mk b ⟶ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S))}
    (C0 : ThetaNullClosure nullPts) {U : Scheme.{0}} {f : U ⟶ S}
    {ξ : B → (Spec (CommRingCat.of ℂ) ⟶ U)} (hξ : IsSeparatingFamily ξ)
    {Θ₁ Θ₂ : Over.mk f ⟶ C0.scheme}
    (h_eq : ∀ a : B, ξ a ≫ Θ₁.left = ξ a ≫ Θ₂.left) :
    Θ₁ = Θ₂ := by
  let Z : Unit → Over S := fun _ ↦ Over.mk (prod.snd : ProjSpace T ⨯ S ⟶ S)
  let u : ∏ᶜ Z ⟶ Z () := Pi.π Z ()
  let v : Z () ⟶ ∏ᶜ Z := Pi.lift fun _ ↦ 𝟙 (Z ())
  have : IsIso u := ⟨⟨v, Pi.hom_ext _ _ fun _ ↦ by simp [u, v], by simp [u, v]⟩⟩
  have h_sep_spec : IsSeparated (specZIsTerminal.from (ProjSpace T)) :=
    isSeparated_projSpace T
  have h_sq : IsPullback prod.fst (prod.snd : ProjSpace T ⨯ S ⟶ S)
      (specZIsTerminal.from (ProjSpace T)) (specZIsTerminal.from S) :=
    .of_is_product' (prodIsProd (ProjSpace T) S) specZIsTerminal
  have : IsSeparated (prod.snd : ProjSpace T ⨯ S ⟶ S) :=
    MorphismProperty.of_isPullback h_sq h_sep_spec
  have : IsSeparated C0.scheme.hom := by
    rw [← (C0.proj ()).w]
    change IsSeparated ((C0.incl.left ≫ u.left) ≫ prod.snd)
    infer_instance
  let e : ∀ a : B, Over.mk (ξ a ≫ f) ⟶ Over.mk f := fun a ↦ Over.homMk (ξ a) rfl
  have h_sep : IsSeparatingFamily fun a : B ↦ (e a).left := hξ
  exact h_sep.hom_ext (fun a ↦ Over.OverMorphism.ext (h_eq a))

end Lib.HilbertModularForms.Geometry.RMModuli
