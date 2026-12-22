-- Bounds for arbitrary real profiles satisfying the listed observations.
-- Python checks compilation, profile witnesses and local projections.
import PhysicsCAS.Profile

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (z0 z1 z2 : ℝ), 0 ≤ z2 →
  (-1 : ℝ) * z2 ≤ (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 z2 : ℝ), (-1 : ℝ) * z0 + (3/10 : ℝ) * z1 ≤ (0 : ℝ) →
  f (4761/2500 : ℝ) ≤ ((-100550252015375/46060210484014 : ℝ) + (-454674741/125000 : ℝ) * z0 + (66309/20000 : ℝ) * z1 + (1 : ℝ) * z2) →
  ConcaveOn ℝ (Set.Ici 0) f →
  ((6174958780795217/184567452500 : ℝ) + (-283830533/15625 : ℝ) * z0 + (-2055650093/1000000 : ℝ) * z1) ≤ f (170569/10000 : ℝ) →
  0 ≤ f (0 : ℝ) →
  f (6889/10000 : ℝ) ≤ ((99751489628120943/73826981000000 : ℝ) + (-15850427/15625 : ℝ) * z0 + (6723/2500 : ℝ) * z1) →
  (-1 : ℝ) * z2 ≤ (-1595321394296017077145809135623/424999761511047789668500000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro f z0 z1 z2 h0 h1 h2 h3 h4 h5
  have c0 := Profile.chord h2 (0 : ℝ) (4761/2500 : ℝ) (170569/10000 : ℝ) (151525/170569 : ℝ) (19044/170569 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1 := Profile.chord h2 (0 : ℝ) (6889/10000 : ℝ) (170569/10000 : ℝ) (163680/170569 : ℝ) (6889/170569 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linear_combination (9026906903254563/184540955000 : ℝ) * h0 + (1 : ℝ) * h1 + (1 : ℝ) * c0 + (19044/170569 : ℝ) * h3 + (151525/170569 : ℝ) * h4 + (516146807742/3063379853 : ℝ) * h5 + (516146807742/3063379853 : ℝ) * c1 + (516146807742/75848111213 : ℝ) * h3 + (84482909491210560/522517638146357 : ℝ) * h4

def claim2 : Prop :=
  (33836286423244105/46060210484014 : ℝ) + (1595321394296017077145809135623/424999761511047789668500000 : ℝ) = (82827690310621089/18454095500000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 z2 : ℝ), (1 : ℝ) * z1 ≤ (45491676250000/69090315726021 : ℝ) →
  f (6889/10000 : ℝ) ≤ ((99751489628120943/73826981000000 : ℝ) + (-15850427/15625 : ℝ) * z0 + (6723/2500 : ℝ) * z1) →
  ConcaveOn ℝ (Set.Ici 0) f →
  ((-100550252015375/46060210484014 : ℝ) + (-454674741/125000 : ℝ) * z0 + (66309/20000 : ℝ) * z1 + (1 : ℝ) * z2) ≤ f (4761/2500 : ℝ) →
  0 ≤ f (0 : ℝ) →
  f (4761/2500 : ℝ) ≤ ((-100550252015375/46060210484014 : ℝ) + (-454674741/125000 : ℝ) * z0 + (66309/20000 : ℝ) * z1 + (1 : ℝ) * z2) →
  ((6174958780795217/184567452500 : ℝ) + (-283830533/15625 : ℝ) * z0 + (-2055650093/1000000 : ℝ) * z1) ≤ f (170569/10000 : ℝ) →
  (1 : ℝ) * z2 ≤ (15714126741684691093219646122087/4021829081345502018864000000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro f z0 z1 z2 h0 h1 h2 h3 h4 h5 h6
  have c0 := Profile.chord h2 (0 : ℝ) (6889/10000 : ℝ) (4761/2500 : ℝ) (12155/19044 : ℝ) (6889/19044 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1 := Profile.chord h2 (0 : ℝ) (4761/2500 : ℝ) (170569/10000 : ℝ) (151525/170569 : ℝ) (19044/170569 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linear_combination (3008968967751521/11642236800000 : ℝ) * h0 + (27692709067/4831528272 : ℝ) * h1 + (27692709067/4831528272 : ℝ) * c0 + (99934558807/48198860352 : ℝ) * h3 + (14634994726495/4000505409216 : ℝ) * h4 + (51735698455/48198860352 : ℝ) * h5 + (51735698455/48198860352 : ℝ) * c1 + (2881164805/24041218992 : ℝ) * h6 + (18981239003375/19906129325376 : ℝ) * h4

def claim4 : Prop :=
  (33836286423244105/46060210484014 : ℝ) + (15714126741684691093219646122087/4021829081345502018864000000 : ℝ) = (252869641032388115705627/54476412645744000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 z2 : ℝ), (-1 : ℝ) * z0 + (3/10 : ℝ) * z1 ≤ (0 : ℝ) →
  f (4761/2500 : ℝ) ≤ ((30971687380717281/9228372625000 : ℝ) + (-454674741/125000 : ℝ) * z0 + (66309/20000 : ℝ) * z1 + (732021/200 : ℝ) * z2) →
  ConcaveOn ℝ (Set.Ici 0) f →
  ((6174958780795217/184567452500 : ℝ) + (-283830533/15625 : ℝ) * z0 + (-2055650093/1000000 : ℝ) * z1 + (-1074213/25 : ℝ) * z2) ≤ f (170569/10000 : ℝ) →
  0 ≤ f (0 : ℝ) →
  0 ≤ z0 →
  (-1 : ℝ) * z2 ≤ (-20949082578223663/467164446755640625 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro f z0 z1 z2 h0 h1 h2 h3 h4 h5
  have c0 := Profile.chord h2 (0 : ℝ) (4761/2500 : ℝ) (170569/10000 : ℝ) (151525/170569 : ℝ) (19044/170569 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linear_combination (696798143/7593393750 : ℝ) * h0 + (3304/27943689 : ℝ) * h1 + (3304/27943689 : ℝ) * c0 + (2208/167257153 : ℝ) * h3 + (1212200/11540743557 : ℝ) * h4 + (3740194259/37966968750 : ℝ) * h5

def claim6 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 z2 : ℝ), (-1 : ℝ) * z0 + (3/10 : ℝ) * z1 ≤ (0 : ℝ) →
  f (328509/125000 : ℝ) ≤ ((-100550252015375/46060210484014 : ℝ) + (-454674741/125000 : ℝ) * z0 + (66309/20000 : ℝ) * z1 + (1 : ℝ) * z2) →
  ConcaveOn ℝ (Set.Ici 0) f →
  ((3674082236229737/590615848000 : ℝ) + (-1409919373/200000 : ℝ) * z0 + (-9287037/200000 : ℝ) * z1) ≤ f (50653/8000 : ℝ) →
  ((67495595705448943/73826981000000 : ℝ) + (-15850427/15625 : ℝ) * z0 + (6723/2500 : ℝ) * z1) ≤ f (571787/1000000 : ℝ) →
  0 ≤ z0 →
  (-1 : ℝ) * z2 ≤ (-277426682148492417763393577/98697675086987436656250 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro f z0 z1 z2 h0 h1 h2 h3 h4 h5
  have c0 := Profile.chord h2 (571787/1000000 : ℝ) (328509/125000 : ℝ) (50653/8000 : ℝ) (529079/822834 : ℝ) (293755/822834 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linear_combination (66425926703/1097112000 : ℝ) * h0 + (1 : ℝ) * h1 + (1 : ℝ) * c0 + (293755/822834 : ℝ) * h3 + (529079/822834 : ℝ) * h4 + (22372581220781/54855600000 : ℝ) * h5

def claim7 : Prop :=
  (33836286423244105/46060210484014 : ℝ) + (277426682148492417763393577/98697675086987436656250 : ℝ) = (560882090479832813458/158196224177484375 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 z2 : ℝ), (-1 : ℝ) * z0 + (3/10 : ℝ) * z1 ≤ (0 : ℝ) →
  f (571787/1000000 : ℝ) ≤ ((99751489628120943/73826981000000 : ℝ) + (-15850427/15625 : ℝ) * z0 + (6723/2500 : ℝ) * z1) →
  ConcaveOn ℝ (Set.Ici 0) f →
  ((-100550252015375/46060210484014 : ℝ) + (-454674741/125000 : ℝ) * z0 + (66309/20000 : ℝ) * z1 + (1 : ℝ) * z2) ≤ f (328509/125000 : ℝ) →
  0 ≤ f (0 : ℝ) →
  0 ≤ z0 →
  (1 : ℝ) * z2 ≤ (123203208905914894010150183/19831799376523277875000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro f z0 z1 z2 h0 h1 h2 h3 h4 h5
  have c0 := Profile.chord h2 (0 : ℝ) (571787/1000000 : ℝ) (328509/125000 : ℝ) (2056285/2628072 : ℝ) (571787/2628072 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linear_combination (83079197/2755600 : ℝ) * h0 + (2628072/571787 : ℝ) * h1 + (2628072/571787 : ℝ) * c0 + (1 : ℝ) * h3 + (2056285/571787 : ℝ) * h4 + (4129280551/4150000 : ℝ) * h5

def claim9 : Prop :=
  (33836286423244105/46060210484014 : ℝ) + (123203208905914894010150183/19831799376523277875000 : ℝ) = (441651450339393980289/63574259013625000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 z2 : ℝ), (-1 : ℝ) * z0 + (3/10 : ℝ) * z1 ≤ (0 : ℝ) →
  f (69/50 : ℝ) ≤ ((-100550252015375/46060210484014 : ℝ) + (-454674741/125000 : ℝ) * z0 + (66309/20000 : ℝ) * z1 + (1 : ℝ) * z2) →
  MonotoneOn f (Set.Ici 0) →
  ((67495595705448943/73826981000000 : ℝ) + (-15850427/15625 : ℝ) * z0 + (6723/2500 : ℝ) * z1) ≤ f (83/100 : ℝ) →
  0 ≤ z0 →
  (-1 : ℝ) * z2 ≤ (-21105323719535368922021/23030105242007000000 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro f z0 z1 z2 h0 h1 h2 h3 h4
  have c0 := Profile.order h2 (83/100 : ℝ) (69/50 : ℝ) (by norm_num) (by norm_num)
  linear_combination (167/80 : ℝ) * h0 + (1 : ℝ) * h1 + (1 : ℝ) * c0 + (1 : ℝ) * h3 + (26208831/10000 : ℝ) * h4

def claim11 : Prop :=
  (33836286423244105/46060210484014 : ℝ) + (21105323719535368922021/23030105242007000000 : ℝ) = (121890792125448943/73826981000000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 z2 : ℝ), f (37/20 : ℝ) ≤ ((4697907130731713/590615848000 : ℝ) + (-1409919373/200000 : ℝ) * z0 + (-9287037/200000 : ℝ) * z1) →
  MonotoneOn f (Set.Ici 0) →
  ((-100550252015375/46060210484014 : ℝ) + (-454674741/125000 : ℝ) * z0 + (66309/20000 : ℝ) * z1 + (1 : ℝ) * z2) ≤ f (69/50 : ℝ) →
  0 ≤ z0 →
  0 ≤ z1 →
  (1 : ℝ) * z2 ≤ (1465900236718427175211/184240841936056000 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro f z0 z1 z2 h0 h1 h2 h3 h4
  have c0 := Profile.order h1 (69/50 : ℝ) (37/20 : ℝ) (by norm_num) (by norm_num)
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * c0 + (1 : ℝ) * h2 + (3412198937/1000000 : ℝ) * h3 + (9950127/200000 : ℝ) * h4

def claim13 : Prop :=
  (33836286423244105/46060210484014 : ℝ) + (1465900236718427175211/184240841936056000 : ℝ) = (5133068702091713/590615848000 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ ((claim7 ∧ (claim8 ∧ claim9)) ∧ ((claim10 ∧ claim11) ∧ (claim12 ∧ claim13)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨check7, ⟨check8, check9⟩⟩, ⟨⟨check10, check11⟩, ⟨check12, check13⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Profile.box
#print axioms Profile.order
#print axioms Profile.chord
#print axioms Profile.ray
#print axioms Profile.radial
#print axioms Profile.mass
#print axioms Profile.nfw
