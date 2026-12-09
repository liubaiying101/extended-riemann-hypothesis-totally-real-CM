module

public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
import Lib.HilbertGalois.Quaternion.ClassNumber
import Lib.HilbertGalois.Quaternion.OrbitalConjugacy
import Lib.HilbertGalois.Quaternion.OrbitalConjugacyBase
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Orbital unfolding and elliptic conjugacy-class bijection

Split with `QuatOrbitalFiber.lean`:
* `sum_quatOrbitalTerm_eq_projConjSum`: unfolds `∑_c quatOrbitalTerm` over
  `ConjClasses (Dˣ / Z_K)`.
* `elliptic_conjClasses_bijection`: canonical bijection between elliptic `GL₂(F)/Z_{K₁(𝔫)}` classes
  and non-central `Dˣ/Z_{K₁^D(𝔫)}` classes preserving trace and norm.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma finite_supp_quatTestFn_on_quot (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (g₀ : D.QuatAdelic) :
    Set.Finite {x : D.Carrierˣ ⧸ D.centerUnitsIn K | φ (g₀⁻¹ * D.diagEmb x.out * g₀) ≠ 0} := by
  let Z := D.centerUnitsIn K; let Γ := D.cosetStab K g₀; let G := D.Carrierˣ ⧸ Z
  let H_q := Γ.map (QuotientGroup.mk' Z)
  have _ : Finite H_q := (cosetStab_image_finite_card D hdef K hopen hcpt g₀).1
  let ι_q : D.Carrierˣ ⧸ Γ → D.QuatAdelic ⧸ K := fun w ↦
    Quotient.liftOn' w (fun γ ↦ QuotientGroup.mk (g₀⁻¹ * D.diagEmb γ * g₀)) fun γ₁ γ₂ h ↦
      QuotientGroup.eq.mpr <| by
        rw [show (g₀⁻¹ * D.diagEmb γ₁ * g₀)⁻¹ * (g₀⁻¹ * D.diagEmb γ₂ * g₀) =
          g₀⁻¹ * D.diagEmb (γ₁⁻¹ * γ₂) * g₀ by rw [map_mul, map_inv]; group]
        exact quat_mem_cosetStab_iff.mp (QuotientGroup.leftRel_apply.mp h)
  have hι_inj : Function.Injective ι_q := fun w₁ w₂ h ↦ by
    induction w₁ using Quotient.inductionOn' with | h γ₁ =>
    induction w₂ using Quotient.inductionOn' with | h γ₂ =>
    apply QuotientGroup.eq.mpr; have hK := QuotientGroup.eq.mp h
    rw [show (g₀⁻¹ * D.diagEmb γ₁ * g₀)⁻¹ * (g₀⁻¹ * D.diagEmb γ₂ * g₀) =
      g₀⁻¹ * D.diagEmb (γ₁⁻¹ * γ₂) * g₀ by rw [map_mul, map_inv]; group] at hK
    exact quat_mem_cosetStab_iff.mpr hK
  let π_q : G → D.Carrierˣ ⧸ Γ := fun x ↦ Quotient.liftOn' x (QuotientGroup.mk (s := Γ)) fun _ _ h ↦
    QuotientGroup.eq.mpr (quat_centerUnitsIn_le_cosetStab g₀ (QuotientGroup.leftRel_apply.mp h))
  refine ((hφ.2.2.preimage hι_inj.injOn).biUnion fun w _ ↦
    Set.finite_range fun h : H_q ↦ QuotientGroup.mk w.out * h.1).subset fun x hx ↦ ?_
  have hx' : φ (g₀⁻¹ * D.diagEmb x.out * g₀) ≠ 0 := hx
  let w : D.Carrierˣ ⧸ Γ := π_q x
  have hπ_x : π_q (QuotientGroup.mk x.out) = w := by rw [QuotientGroup.out_eq']
  have hs : w.out⁻¹ * x.out ∈ Γ := QuotientGroup.eq.mp
    (by rw [QuotientGroup.out_eq']; exact hπ_x.symm)
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K (g₀⁻¹ * D.diagEmb w.out * g₀)
  have hφ_w : ι_q w ∈ {r : D.QuatAdelic ⧸ K | φ r.out ≠ 0} := by
    have hmk : ι_q w = QuotientGroup.mk (g₀⁻¹ * D.diagEmb w.out * g₀) := by
      (conv_lhs => rw [← QuotientGroup.out_eq' w]); rfl
    change φ (ι_q w).out ≠ 0; rw [hmk, hu, hφ.2.1 _ u.2]
    have h1 : g₀⁻¹ * D.diagEmb x.out * g₀ =
        (g₀⁻¹ * D.diagEmb w.out * g₀) * (g₀⁻¹ * D.diagEmb (w.out⁻¹ * x.out) * g₀) := by
      rw [show x.out = w.out * (w.out⁻¹ * x.out) by group, map_mul]; group
    rwa [h1, hφ.2.1 _ (quat_mem_cosetStab_iff.mp hs)] at hx'
  refine Set.mem_iUnion₂.mpr ⟨w, hφ_w, ⟨QuotientGroup.mk (w.out⁻¹ * x.out),
    Subgroup.mem_map_of_mem _ hs⟩, ?_⟩
  change QuotientGroup.mk (w.out * (w.out⁻¹ * x.out)) = x; rw [mul_inv_cancel_left, QuotientGroup.out_eq']

/-- Unfolding the total definite quaternion orbital sum into `ConjClasses (Dˣ / Z_K)`. -/
theorem sum_quatOrbitalTerm_eq_projConjSum (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (k : ℕ) (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : ∀ γ ∈ D.centerUnitsIn K, D.weightRep (QuatWeight.parallel k) γ = 1)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) :
    ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits), quatOrbitalTerm D k K φ c =
      ∑' c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K),
        LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) c'.out.out) *
          ∑' q : Quotient (quatEllDoubleCosetSetoid D K c'.out.out),
            ((quatEllStabCard D K c'.out.out q.out : ℂ)⁻¹) *
              φ (q.out⁻¹ * D.diagEmb c'.out.out * q.out) := by
  have : Finite (QuatDoubleCoset D K) := D.finite_quatDoubleCoset_of_definite hdef K hopen
  have : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  let G := D.Carrierˣ ⧸ D.centerUnitsIn K
  let T_all : Finset G := Finset.univ.biUnion fun q : QuatDoubleCoset D K ↦
    (finite_supp_quatTestFn_on_quot D hdef K hopen hcpt hφ q.out).toFinset
  have hT_all (q : QuatDoubleCoset D K) (x : G) (hx : x ∉ T_all) :
      φ (q.out⁻¹ * D.diagEmb x.out * q.out) = 0 := by
    by_contra hne; exact hx (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, (Set.Finite.mem_toFinset _).mpr hne⟩)
  let toConj : G → ConjClasses (D.Carrierˣ ⧸ D.centerUnits) := fun x ↦
    ConjClasses.mk (QuotientGroup.map (D.centerUnitsIn K) D.centerUnits (MonoidHom.id _) inf_le_left x)
  let C_all : Finset (ConjClasses (D.Carrierˣ ⧸ D.centerUnits)) := T_all.image toConj
  have horb_vanish (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits)) (hc : c ∉ C_all) :
      quatOrbitalTerm D k K φ c = 0 := by
    simp only [quatOrbitalTerm]
    have h0 (q : QuatDoubleCoset D K) (γ : {x : G // toConj x = c}) :
        φ (q.out⁻¹ * D.diagEmb γ.1.out * q.out) = 0 := hT_all q γ.1 fun hm ↦ hc (Finset.mem_image.mpr ⟨γ.1, hm, γ.2⟩)
    simp [h0]
  have horb_eq (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits)) :
      quatOrbitalTerm D k K φ c = ∑ q : QuatDoubleCoset D K, (D.stabProjCard K q.out : ℂ)⁻¹ *
        ∑ x ∈ T_all with toConj x = c, φ (q.out⁻¹ * D.diagEmb x.out * q.out) *
          LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.out) := by
    simp only [quatOrbitalTerm, tsum_fintype]; refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
    let S_c : Finset {x : G // toConj x = c} :=
      (T_all.filter (fun x ↦ toConj x = c)).subtype (fun x ↦ toConj x = c)
    rw [tsum_eq_sum (s := S_c) fun γ hγ ↦ by
      rw [hT_all q γ.1 fun hm ↦ hγ (by simp [S_c, Finset.mem_subtype, Finset.mem_filter, hm, γ.2]), zero_mul]]
    exact Finset.sum_nbij (s := S_c) (t := T_all.filter (fun x ↦ toConj x = c))
      (fun x : {x : G // toConj x = c} ↦ x.1) (fun x hx ↦ Finset.mem_subtype.mp hx) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_subtype.mpr hx, rfl⟩) (fun _ _ ↦ rfl)
  have hlhs : ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnits), quatOrbitalTerm D k K φ c =
      ∑ c' ∈ T_all.image ConjClasses.mk, ∑ q : QuatDoubleCoset D K, (D.stabProjCard K q.out : ℂ)⁻¹ *
        ∑ x ∈ T_all with ConjClasses.mk x = c', φ (q.out⁻¹ * D.diagEmb x.out * q.out) *
          LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.out) := by
    rw [tsum_eq_sum (s := C_all) fun c hc ↦ horb_vanish c hc]; simp_rw [horb_eq]; rw [Finset.sum_comm]
    have hq_eq : ∑ q : QuatDoubleCoset D K, ∑ c ∈ C_all, (D.stabProjCard K q.out : ℂ)⁻¹ *
          ∑ x ∈ T_all with toConj x = c, φ (q.out⁻¹ * D.diagEmb x.out * q.out) *
            LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.out) =
        ∑ q : QuatDoubleCoset D K, (D.stabProjCard K q.out : ℂ)⁻¹ *
          ∑ x ∈ T_all, φ (q.out⁻¹ * D.diagEmb x.out * q.out) *
            LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.out) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
      exact Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image.mpr ⟨x, hx, rfl⟩) _
    rw [hq_eq, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (fun x hx ↦ Finset.mem_image_of_mem _ hx) _, Finset.mul_sum]
  have hrhs_vanish (c' : ConjClasses G) (hc' : c' ∉ T_all.image ConjClasses.mk) :
      LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) c'.out.out) *
        ∑' p : Quotient (quatEllDoubleCosetSetoid D K c'.out.out),
          ((quatEllStabCard D K c'.out.out p.out : ℂ)⁻¹) * φ (p.out⁻¹ * D.diagEmb c'.out.out * p.out) = 0 := by
    have h0 (p : Quotient (quatEllDoubleCosetSetoid D K c'.out.out)) :
        φ (p.out⁻¹ * D.diagEmb c'.out.out * p.out) = 0 := by
      by_contra hne; let q := Quotient.mk (quatDoubleCosetSetoid D K) p.out
      obtain ⟨γ, u, hu⟩ := Quotient.exact (Quotient.out_eq q)
      let x : G := QuotientGroup.mk (γ⁻¹ * c'.out.out * γ)
      have hx_eq : x ∈ T_all := by
        by_contra hnot; have h1 := hT_all q x hnot
        obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (D.centerUnitsIn K) (γ⁻¹ * c'.out.out * γ)
        rw [show x.out = (γ⁻¹ * c'.out.out * γ) * z.1 from hz, map_mul,
          show q.out⁻¹ * (D.diagEmb (γ⁻¹ * c'.out.out * γ) * D.diagEmb z.1) * q.out =
            (q.out⁻¹ * D.diagEmb (γ⁻¹ * c'.out.out * γ)) * (D.diagEmb z.1 * q.out) by group,
          ← quat_diagEmb_center_comm D z.2.1 q.out, ← mul_assoc, hφ.2.1 _ z.2.2] at h1
        rw [hu, show (D.diagEmb γ * q.out * u.1)⁻¹ * D.diagEmb c'.out.out * (D.diagEmb γ * q.out * u.1) =
            u.1⁻¹ * ((q.out⁻¹ * D.diagEmb (γ⁻¹ * c'.out.out * γ) * q.out) * u.1) by
          rw [map_mul, map_mul, map_inv]; group, hφ.1 _ (K.inv_mem u.2), hφ.2.1 _ u.2] at hne
        exact hne h1
      have hxc : ConjClasses.mk x = c' := by
        have h1 : ConjClasses.mk x = ConjClasses.mk (QuotientGroup.mk c'.out.out : G) :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨QuotientGroup.mk γ, by
            dsimp only [x]; rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
            congr 1; group⟩)
        rw [h1, QuotientGroup.out_eq', conjClasses_mk_out]
      exact hc' (Finset.mem_image.mpr ⟨x, hx_eq, hxc⟩)
    simp [h0]
  rw [hlhs, tsum_eq_sum (s := T_all.image ConjClasses.mk) fun c' hc' ↦ hrhs_vanish c' hc']
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  let δ := c'.out.out; let π : Quotient (quatEllDoubleCosetSetoid D K δ) → QuatDoubleCoset D K :=
    fun p ↦ Quotient.mk (quatDoubleCosetSetoid D K) p.out
  have hper (q : QuatDoubleCoset D K) :=
    quatOrbital_per_class_per_doubleCoset D hdef k K hopen hcpt hZ hφ T_all hT_all c' q
  have hsum_eq : ∑ q : QuatDoubleCoset D K, (D.stabProjCard K q.out : ℂ)⁻¹ *
      ∑ x ∈ T_all with ConjClasses.mk x = c', φ (q.out⁻¹ * D.diagEmb x.out * q.out) *
        LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) x.out) =
      LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ) *
        ∑ q : QuatDoubleCoset D K, ∑' p : {p : Quotient (quatEllDoubleCosetSetoid D K δ) // π p = q},
          ((quatEllStabCard D K δ p.1.out : ℂ)⁻¹) * φ (p.1.out⁻¹ * D.diagEmb δ * p.1.out) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ (hper q).2
  rw [hsum_eq]; congr 1
  let f : Quotient (quatEllDoubleCosetSetoid D K δ) → ℂ :=
    fun p ↦ ((quatEllStabCard D K δ p.out : ℂ)⁻¹) * φ (p.out⁻¹ * D.diagEmb δ * p.out)
  have hind (q : QuatDoubleCoset D K) : Summable ({p | π p = q}.indicator f) :=
    (summable_subtype_iff_indicator (s := {p | π p = q})).mp (hper q).1
  calc ∑ q : QuatDoubleCoset D K, ∑' p : {p // π p = q}, f p.1
      = ∑ q : QuatDoubleCoset D K, ∑' p, ({p | π p = q}.indicator f p) :=
        Finset.sum_congr rfl fun q _ ↦ tsum_subtype {p | π p = q} f
    _ = ∑' p, ∑ q : QuatDoubleCoset D K, ({p | π p = q}.indicator f p) :=
        (Summable.tsum_finsetSum fun q _ ↦ hind q).symm
    _ = ∑' p, f p := tsum_congr fun p ↦ by
        rw [Finset.sum_eq_single (π p) (fun q _ hq ↦ Set.indicator_of_notMem (by simp [hq.symm]) _)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        exact Set.indicator_of_mem rfl _

omit [NumberField F] [IsTotallyReal F] in
private lemma conjClasses_quot_eq_iff {G : Type*} [Group G] (Z : Subgroup G) [Z.Normal]
    {x₁ x₂ : G} :
    ConjClasses.mk (QuotientGroup.mk x₁ : G ⧸ Z) = ConjClasses.mk (QuotientGroup.mk x₂) ↔
      ∃ (g : G) (z : Z), g * x₁ * g⁻¹ = z.1 * x₂ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨gq, hgq⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
    have hgq' : (QuotientGroup.mk (g * x₁ * g⁻¹) : G ⧸ Z) = QuotientGroup.mk x₂ := by
      simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hgq
    have hq : (g * x₁ * g⁻¹)⁻¹ * x₂ ∈ Z := QuotientGroup.eq.mp hgq'
    have hz : (g * x₁ * g⁻¹) * x₂⁻¹ ∈ Z := by
      have h1 := ‹Z.Normal›.conj_mem _ (Z.inv_mem hq) (g * x₁ * g⁻¹)
      rwa [show (g * x₁ * g⁻¹) * ((g * x₁ * g⁻¹)⁻¹ * x₂)⁻¹ * (g * x₁ * g⁻¹)⁻¹ =
        (g * x₁ * g⁻¹) * x₂⁻¹ by group] at h1
    exact ⟨g, ⟨_, hz⟩, by group⟩
  · rintro ⟨g, z, h⟩; refine ⟨QuotientGroup.mk g, ?_⟩
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h,
      QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr z.2, one_mul]

/-- Canonical bijection between totally imaginary elliptic `GL₂(F)/Z_{K₁(𝔫)}` conjugacy classes and
non-central `Dˣ/Z_{K₁^D(𝔫)}` conjugacy classes preserving trace and norm (up to `Z_{K₁(𝔫)}`). -/
theorem elliptic_conjClasses_bijection (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ f : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) //
            IsTotallyImaginaryElliptic c'.out.out} ≃
          {c'' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn (D.K1Quat e 𝔫)) //
            c''.out.out ∉ D.centerUnits},
      ∀ c', ∃ δ : D.Carrierˣ,
        ConjClasses.mk (QuotientGroup.mk δ : D.Carrierˣ ⧸ D.centerUnitsIn (D.K1Quat e 𝔫)) =
          (f c').1 ∧
        D.trd δ.val = Matrix.trace (c'.1.out.out : Matrix (Fin 2) (Fin 2) F) ∧
        D.nrd δ.val = (c'.1.out.out.det : F) := by
  let K := D.K1Quat e 𝔫
  have hfin : D.ramFinPlaces = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ hv ⟨e.localSplit v⟩
  have hgl2_sc {γ₁ γ₂ g : GL (Fin 2) F} {a : Fˣ}
      (h : g * γ₁ * g⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) a * γ₂) :
      Matrix.trace (γ₁ : Matrix (Fin 2) (Fin 2) F) = (a : F) * Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F) ∧
      (γ₁.det : F) = (a : F) ^ 2 * (γ₂.det : F) := by
    have htr : Matrix.trace γ₁.val = Matrix.trace (g * γ₁ * g⁻¹).val := by
      change Matrix.trace γ₁.val = Matrix.trace (g.val * γ₁.val * g.inv)
      rw [Matrix.trace_mul_comm (g.val * γ₁.val) g.inv, ← mul_assoc, g.inv_val, one_mul]
    have hdet : (γ₁.det : F) = ((g * γ₁ * g⁻¹).det : F) := by simp [map_mul, map_inv, mul_comm]
    change Matrix.trace γ₁.val = _ ∧ _; rw [htr, hdet, h]
    exact ⟨by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, mul_add],
      by simp [Matrix.GeneralLinearGroup.det_scalar, map_mul, sq]⟩
  have hquat_sc {δ₁ δ₂ g : D.Carrierˣ} {a : Fˣ} (h : g * δ₁ * g⁻¹ = D.centerUnitsHom a * δ₂) :
      D.trd δ₁.val = (a : F) * D.trd δ₂.val ∧ D.nrd δ₁.val = (a : F) ^ 2 * D.nrd δ₂.val := by
    have htr_c (x y : D.Carrier) : D.trd (x * y) = D.trd (y * x) := by simp [QuatAlg.trd, quatTrd]; ring
    have htr : D.trd δ₁.val = D.trd (g * δ₁ * g⁻¹).val := by
      change D.trd δ₁.val = D.trd (g.val * δ₁.val * g.inv)
      rw [htr_c (g.val * δ₁.val) g.inv, ← mul_assoc, g.inv_val, one_mul]
    have hnrd : D.nrd δ₁.val = D.nrd (g * δ₁ * g⁻¹).val := by
      change D.nrd δ₁.val = D.nrd (g.val * δ₁.val * g.inv)
      rw [map_mul, map_mul, mul_comm (D.nrd g.val * D.nrd δ₁.val), ← mul_assoc, ← map_mul, g.inv_val, map_one, one_mul]
    rw [htr, hnrd, h]; refine ⟨?_, ?_⟩
    · change D.trd (algebraMap F D.Carrier a.val * δ₂.val) = (a : F) * D.trd δ₂.val
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
    · change D.nrd (algebraMap F D.Carrier a.val * δ₂.val) = (a : F) ^ 2 * D.nrd δ₂.val
      rw [map_mul, show D.nrd (algebraMap F D.Carrier a.val) = (a : F) ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
  have hell_iff {γ₁ γ₂ : GL (Fin 2) F}
      (h : ConjClasses.mk (QuotientGroup.mk γ₁ : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) =
        ConjClasses.mk (QuotientGroup.mk γ₂)) : IsTotallyImaginaryElliptic γ₁ ↔ IsTotallyImaginaryElliptic γ₂ := by
    obtain ⟨g, ⟨_, ⟨a, rfl⟩, _⟩, hg⟩ := (conjClasses_quot_eq_iff (gl2CenterUnitsIn 𝔫)).mp h
    obtain ⟨htr, hdet⟩ := hgl2_sc hg
    have ha0 (τ : InfinitePlace F) : 0 < (realEmb τ (a : F)) ^ 2 := sq_pos_of_ne_zero ((map_ne_zero _).mpr a.ne_zero)
    refine ⟨fun h₁ τ ↦ ?_, fun h₂ τ ↦ ?_⟩
    · have := h₁ τ; rw [htr, hdet, map_mul, map_mul, map_pow, mul_pow] at this; nlinarith [ha0 τ]
    · have := h₂ τ; change (realEmb τ (Matrix.trace γ₁.val)) ^ 2 < 4 * realEmb τ (γ₁.det : F)
      rw [htr, hdet, map_mul, map_mul, map_pow, mul_pow]; nlinarith [ha0 τ]
  have hnc_iff {δ₁ δ₂ : D.Carrierˣ}
      (h : ConjClasses.mk (QuotientGroup.mk δ₁ : D.Carrierˣ ⧸ D.centerUnitsIn K) =
        ConjClasses.mk (QuotientGroup.mk δ₂)) : δ₁ ∈ D.centerUnits ↔ δ₂ ∈ D.centerUnits := by
    obtain ⟨g, z, hg⟩ := (conjClasses_quot_eq_iff (D.centerUnitsIn K)).mp h
    have hinv : δ₁ = g⁻¹ * (z.1 * δ₂) * g := by rw [← hg]; group
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have hconj := D.instNormal_centerUnits.conj_mem _ h1 g; rw [hg] at hconj
      simpa using D.centerUnits.mul_mem (D.centerUnits.inv_mem z.2.1) hconj
    · rw [hinv]; exact D.instNormal_centerUnits.conj_mem _ (D.centerUnits.mul_mem z.2.1 h2) g⁻¹
  have hnot_cent {δ : D.Carrierˣ} {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ)
      (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) (hnrd : D.nrd δ.val = (γ.det : F)) :
      δ ∉ D.centerUnits := by
    rintro ⟨a, rfl⟩; obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F)); have h1 := hγ τ
    rw [← htr, show D.trd (D.centerUnitsHom a).val = 2 * (a : F) by simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd],
      ← hnrd, show D.nrd (D.centerUnitsHom a).val = (a : F) ^ 2 by simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq],
      map_mul, map_ofNat, map_pow] at h1
    linarith [sq_nonneg (realEmb τ (a : F))]
  let toδ (c' : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) // IsTotallyImaginaryElliptic c'.out.out}) :=
    exists_quat_embedding_of_totallyImaginaryElliptic D hfin c'.2
  let toγ (c'' : {c'' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) // c''.out.out ∉ D.centerUnits}) :=
    exists_totallyImaginaryElliptic_of_definite_noncentral D hdef c''.2
  let toFun (c' : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) // IsTotallyImaginaryElliptic c'.out.out}) :
      {c'' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) // c''.out.out ∉ D.centerUnits} :=
    let δ := (toδ c').choose
    let c'' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) := ConjClasses.mk (QuotientGroup.mk δ)
    ⟨c'', (hnc_iff (by rw [QuotientGroup.out_eq', conjClasses_mk_out])).not.mpr
      (hnot_cent c'.2 (toδ c').choose_spec.1 (toδ c').choose_spec.2)⟩
  let invFun (c'' : {c'' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) // c''.out.out ∉ D.centerUnits}) :
      {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) // IsTotallyImaginaryElliptic c'.out.out} :=
    let γ := (toγ c'').choose
    let c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) := ConjClasses.mk (QuotientGroup.mk γ)
    ⟨c', (hell_iff (by rw [QuotientGroup.out_eq', conjClasses_mk_out])).mpr (toγ c'').choose_spec.1⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun c' ↦ ⟨(toδ c').choose, rfl, (toδ c').choose_spec.1, (toδ c').choose_spec.2⟩⟩
  · intro c'; apply Subtype.ext
    let δ₁ := (toδ c').choose; let c'' := (toFun c').1; let γ₂ := (toγ (toFun c')).choose
    obtain ⟨g, z, hg⟩ := (conjClasses_quot_eq_iff (D.centerUnitsIn K)).mp
      (by rw [QuotientGroup.out_eq', conjClasses_mk_out] :
        ConjClasses.mk (QuotientGroup.mk c''.out.out : D.Carrierˣ ⧸ D.centerUnitsIn K) = ConjClasses.mk (QuotientGroup.mk δ₁))
    obtain ⟨a, ha_eq⟩ := z.2.1
    obtain ⟨htr, hnrd⟩ := hquat_sc (by rwa [← ha_eq] at hg : g * c''.out.out * g⁻¹ = D.centerUnitsHom a * δ₁)
    have ha_gl2 := (adelicSplitIso_centerUnitsIn_iff D e 𝔫 a).mp (ha_eq.symm ▸ z.2)
    have htr_eq : Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F) =
        Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin 2) a * c'.1.out.out : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
      rw [(toγ (toFun c')).choose_spec.2.1, htr, (toδ c').choose_spec.1]
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, mul_add]
    have hdet_eq : γ₂.det = (Matrix.GeneralLinearGroup.scalar (Fin 2) a * c'.1.out.out).det := by
      apply Units.ext
      rw [(toγ (toFun c')).choose_spec.2.2, hnrd, (toδ c').choose_spec.2]
      simp [Matrix.GeneralLinearGroup.det_scalar, map_mul, sq]
    obtain ⟨h, hh⟩ := (gl2_conj_iff_trace_det_eq (toγ (toFun c')).choose_spec.1).mpr ⟨htr_eq, hdet_eq⟩
    exact ((conjClasses_quot_eq_iff (gl2CenterUnitsIn 𝔫)).mpr ⟨h, ⟨_, ha_gl2⟩, hh⟩).trans
      (by rw [QuotientGroup.out_eq', conjClasses_mk_out])
  · intro c''; apply Subtype.ext
    let γ₁ := (toγ c'').choose; let c' := (invFun c'').1; let δ₂ := (toδ (invFun c'')).choose
    obtain ⟨h, ⟨_, ⟨a, rfl⟩, ha⟩, hh⟩ := (conjClasses_quot_eq_iff (gl2CenterUnitsIn 𝔫)).mp
      (by rw [QuotientGroup.out_eq', conjClasses_mk_out] :
        ConjClasses.mk (QuotientGroup.mk c'.out.out : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = ConjClasses.mk (QuotientGroup.mk γ₁))
    obtain ⟨htr, hdet⟩ := hgl2_sc hh
    have ha_D := (adelicSplitIso_centerUnitsIn_iff D e 𝔫 a).mpr ⟨⟨a, rfl⟩, ha⟩
    have htr_eq : D.trd δ₂.val = D.trd (D.centerUnitsHom a * c''.1.out.out).val := by
      rw [(toδ (invFun c'')).choose_spec.1, htr, (toγ c'').choose_spec.2.1]
      change _ = D.trd (algebraMap F D.Carrier a.val * c''.1.out.out.val)
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
    have hnrd_eq : D.nrd δ₂.val = D.nrd (D.centerUnitsHom a * c''.1.out.out).val := by
      rw [(toδ (invFun c'')).choose_spec.2, hdet, (toγ c'').choose_spec.2.2]
      change _ = D.nrd (algebraMap F D.Carrier a.val * c''.1.out.out.val)
      rw [map_mul, show D.nrd (algebraMap F D.Carrier a.val) = (a : F) ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
    have hδ₂_nc : δ₂ ∉ D.centerUnits :=
      hnot_cent (invFun c'').2 (toδ (invFun c'')).choose_spec.1 (toδ (invFun c'')).choose_spec.2
    obtain ⟨g, hg⟩ := (quat_conj_iff_trd_nrd_eq D hdef hδ₂_nc).mpr ⟨htr_eq, hnrd_eq⟩
    exact ((conjClasses_quot_eq_iff (D.centerUnitsIn K)).mpr ⟨g, ⟨_, ha_D⟩, hg⟩).trans
      (by rw [QuotientGroup.out_eq', conjClasses_mk_out])

end Lib.HilbertGalois
