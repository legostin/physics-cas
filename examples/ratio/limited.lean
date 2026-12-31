-- Upper witnesses and sharpness apply only to the strict polynomial tests.
import PhysicsCAS.Ratio

noncomputable section
namespace Generated
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 x3 : ℝ) :=
    (411824311/172808693 : ℝ) * x0^3 +
    (1516734684/172808693 : ℝ) * x0^2 * x1 +
    (-2343541005/172808693 : ℝ) * x0^2 * x2 +
    (403596775/172808693 : ℝ) * x0^2 * x3 +
    (1971716525/172808693 : ℝ) * x0 * x1^2 +
    (-2884536968/172808693 : ℝ) * x0 * x1 * x2 +
    (2616410605/172808693 : ℝ) * x0 * x1 * x3 +
    (734433487/172808693 : ℝ) * x0 * x2^2 +
    (2415364240/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (1151020494/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (9797339849/172808693 : ℝ) * x1 * x2^2 +
    (8500812620/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (8953364692/172808693 : ℝ) * x2^3 +
    (7379882960/172808693 : ℝ) * x2^2 * x3 +
    (1965113000/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRoot (x0 x1 x2 x3 : ℝ) :=
    (-276618220/172808693 : ℝ) * x0^3 +
    (1525111407/172808693 : ℝ) * x0^2 * x1 +
    (2489517917/172808693 : ℝ) * x0^2 * x2 +
    (924815095/172808693 : ℝ) * x0^2 * x3 +
    (4045420841/172808693 : ℝ) * x0 * x1^2 +
    (1915015062/172808693 : ℝ) * x0 * x1 * x2 +
    (3137628925/172808693 : ℝ) * x0 * x1 * x3 +
    (-7582721705/172808693 : ℝ) * x0 * x2^2 +
    (330490960/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (-8582111134/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (-6836970535/172808693 : ℝ) * x1 * x2^2 +
    (4331066060/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (8953364692/172808693 : ℝ) * x2^3 +
    (7379882960/172808693 : ℝ) * x2^2 * x3 +
    (1965113000/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def fRootL (x0 x1 x2 x3 : ℝ) :=
    (411824311/172808693 : ℝ) * x0^3 +
    (1516734684/172808693 : ℝ) * x0^2 * x1 +
    (-1108068072/172808693 : ℝ) * x0^2 * x2 +
    (403596775/172808693 : ℝ) * x0^2 * x3 +
    (1971716525/172808693 : ℝ) * x0 * x1^2 +
    (148932400/172808693 : ℝ) * x0 * x1 * x2 +
    (2616410605/172808693 : ℝ) * x0 * x1 * x3 +
    (-2717175590/172808693 : ℝ) * x0 * x2^2 +
    (3222557790/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (3122737019/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (8429537565/172808693 : ℝ) * x1 * x2^2 +
    (11117223225/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (7756081485/172808693 : ℝ) * x2^3 +
    (10198843975/172808693 : ℝ) * x2^2 * x3 +
    (2472854850/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRootL (x0 x1 x2 x3 : ℝ) :=
    (-276618220/172808693 : ℝ) * x0^3 +
    (1525111407/172808693 : ℝ) * x0^2 * x1 +
    (1659663257/172808693 : ℝ) * x0^2 * x2 +
    (924815095/172808693 : ℝ) * x0^2 * x3 +
    (4045420841/172808693 : ℝ) * x0 * x1^2 +
    (4965237876/172808693 : ℝ) * x0 * x1 * x2 +
    (3137628925/172808693 : ℝ) * x0 * x1 * x3 +
    (-3433540531/172808693 : ℝ) * x0 * x2^2 +
    (2180121150/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (-4536690293/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (-3396844066/172808693 : ℝ) * x1 * x2^2 +
    (7468694985/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (3583542684/172808693 : ℝ) * x2^3 +
    (8635189015/172808693 : ℝ) * x2^2 * x3 +
    (2472854850/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def fRootLL (x0 x1 x2 x3 : ℝ) :=
    (411824311/172808693 : ℝ) * x0^3 +
    (1516734684/172808693 : ℝ) * x0^2 * x1 +
    (127404861/172808693 : ℝ) * x0^2 * x2 +
    (403596775/172808693 : ℝ) * x0^2 * x3 +
    (1971716525/172808693 : ℝ) * x0 * x1^2 +
    (3182401768/172808693 : ℝ) * x0 * x1 * x2 +
    (2616410605/172808693 : ℝ) * x0 * x1 * x3 +
    (-3697838801/172808693 : ℝ) * x0 * x2^2 +
    (4029751340/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (5094453544/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (10095204649/172808693 : ℝ) * x1 * x2^2 +
    (13733633830/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (4342662134/172808693 : ℝ) * x2^3 +
    (13824998540/172808693 : ℝ) * x2^2 * x3 +
    (2980596700/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRootLL (x0 x1 x2 x3 : ℝ) :=
    (-276618220/172808693 : ℝ) * x0^3 +
    (1525111407/172808693 : ℝ) * x0^2 * x1 +
    (829808597/172808693 : ℝ) * x0^2 * x2 +
    (924815095/172808693 : ℝ) * x0^2 * x3 +
    (4045420841/172808693 : ℝ) * x0 * x1^2 +
    (8015460690/172808693 : ℝ) * x0 * x1 * x2 +
    (3137628925/172808693 : ℝ) * x0 * x1 * x3 +
    (-944068677/172808693 : ℝ) * x0 * x2^2 +
    (4029751340/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (-491269452/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (3093505217/172808693 : ℝ) * x1 * x2^2 +
    (10606323910/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (1533047190/172808693 : ℝ) * x2^3 +
    (11740125260/172808693 : ℝ) * x2^2 * x3 +
    (2980596700/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def fRootLLL (x0 x1 x2 x3 : ℝ) :=
    (411824311/172808693 : ℝ) * x0^3 +
    (1516734684/172808693 : ℝ) * x0^2 * x1 +
    (1362877794/172808693 : ℝ) * x0^2 * x2 +
    (403596775/172808693 : ℝ) * x0^2 * x3 +
    (1971716525/172808693 : ℝ) * x0 * x1^2 +
    (6215871136/172808693 : ℝ) * x0 * x1 * x2 +
    (2616410605/172808693 : ℝ) * x0 * x1 * x3 +
    (-2207556146/172808693 : ℝ) * x0 * x2^2 +
    (4836944890/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (7066170069/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (14794341101/172808693 : ℝ) * x1 * x2^2 +
    (16350044435/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (1184052505/172808693 : ℝ) * x2^3 +
    (18258346655/172808693 : ℝ) * x2^2 * x3 +
    (3488338550/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRootLLL (x0 x1 x2 x3 : ℝ) :=
    (-276618220/172808693 : ℝ) * x0^3 +
    (1525111407/172808693 : ℝ) * x0^2 * x1 +
    (-46063/172808693 : ℝ) * x0^2 * x2 +
    (924815095/172808693 : ℝ) * x0^2 * x3 +
    (4045420841/172808693 : ℝ) * x0 * x1^2 +
    (11065683504/172808693 : ℝ) * x0 * x1 * x2 +
    (3137628925/172808693 : ℝ) * x0 * x1 * x3 +
    (-114306143/172808693 : ℝ) * x0 * x2^2 +
    (5879381530/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (3554151389/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (12634077314/172808693 : ℝ) * x1 * x2^2 +
    (13743952835/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (1142168890/172808693 : ℝ) * x2^3 +
    (16694691695/172808693 : ℝ) * x2^2 * x3 +
    (3488338550/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def fRootLLLL (x0 x1 x2 x3 : ℝ) :=
    (411824311/172808693 : ℝ) * x0^3 +
    (1516734684/172808693 : ℝ) * x0^2 * x1 +
    (2598350727/172808693 : ℝ) * x0^2 * x2 +
    (403596775/172808693 : ℝ) * x0^2 * x3 +
    (1971716525/172808693 : ℝ) * x0 * x1^2 +
    (9249340504/172808693 : ℝ) * x0 * x1 * x2 +
    (2616410605/172808693 : ℝ) * x0 * x1 * x3 +
    (1753672375/172808693 : ℝ) * x0 * x2^2 +
    (5644138440/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (9037886594/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (22526946921/172808693 : ℝ) * x1 * x2^2 +
    (18966455040/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (751198464/172808693 : ℝ) * x2^3 +
    (23498888320/172808693 : ℝ) * x2^2 * x3 +
    (3996080400/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRootLLLL (x0 x1 x2 x3 : ℝ) :=
    (-276618220/172808693 : ℝ) * x0^3 +
    (1525111407/172808693 : ℝ) * x0^2 * x1 +
    (-829900723/172808693 : ℝ) * x0^2 * x2 +
    (924815095/172808693 : ℝ) * x0^2 * x3 +
    (4045420841/172808693 : ℝ) * x0 * x1^2 +
    (14115906318/172808693 : ℝ) * x0 * x1 * x2 +
    (3137628925/172808693 : ℝ) * x0 * x1 * x3 +
    (-944252929/172808693 : ℝ) * x0 * x2^2 +
    (7729011720/172808693 : ℝ) * x0 * x2 * x3 +
    (507741850/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (7599572230/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (25224872225/172808693 : ℝ) * x1 * x2^2 +
    (16881581760/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (751198464/172808693 : ℝ) * x2^3 +
    (23498888320/172808693 : ℝ) * x2^2 * x3 +
    (3996080400/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

theorem checkRootLLLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLLLL x0 x1 x2 x3 ∨ 0 ≤ gRootLLLL x0 x1 x2 x3 := by
  left
  unfold fRootLLLL
  positivity

def fRootLLLR (x0 x1 x2 x3 : ℝ) :=
    (751198464/172808693 : ℝ) * x0^3 +
    (22526946921/172808693 : ℝ) * x0^2 * x1 +
    (499923017/172808693 : ℝ) * x0^2 * x2 +
    (23498888320/172808693 : ℝ) * x0^2 * x3 +
    (9037886594/172808693 : ℝ) * x0 * x1^2 +
    (35804553338/172808693 : ℝ) * x0 * x1 * x2 +
    (18966455040/172808693 : ℝ) * x0 * x1 * x3 +
    (1344601369/172808693 : ℝ) * x0 * x2^2 +
    (41353638200/172808693 : ℝ) * x0 * x2 * x3 +
    (3996080400/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (7066170069/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (14794341101/172808693 : ℝ) * x1 * x2^2 +
    (16350044435/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (1184052505/172808693 : ℝ) * x2^3 +
    (18258346655/172808693 : ℝ) * x2^2 * x3 +
    (3488338550/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRootLLLR (x0 x1 x2 x3 : ℝ) :=
    (751198464/172808693 : ℝ) * x0^3 +
    (25224872225/172808693 : ℝ) * x0^2 * x1 +
    (3197848321/172808693 : ℝ) * x0^2 * x2 +
    (23498888320/172808693 : ℝ) * x0^2 * x3 +
    (7599572230/172808693 : ℝ) * x0 * x1^2 +
    (36333838132/172808693 : ℝ) * x0 * x1 * x2 +
    (16881581760/172808693 : ℝ) * x0 * x1 * x3 +
    (3312200527/172808693 : ℝ) * x0 * x2^2 +
    (39268764920/172808693 : ℝ) * x0 * x2 * x3 +
    (3996080400/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (3554151389/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (12634077314/172808693 : ℝ) * x1 * x2^2 +
    (13743952835/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (1142168890/172808693 : ℝ) * x2^3 +
    (16694691695/172808693 : ℝ) * x2^2 * x3 +
    (3488338550/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

theorem checkRootLLLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLLLR x0 x1 x2 x3 ∨ 0 ≤ gRootLLLR x0 x1 x2 x3 := by
  left
  unfold fRootLLLR
  positivity

theorem checkRootLLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLLL x0 x1 x2 x3 ∨ 0 ≤ gRootLLL x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have feq : fRootLLL x0 x1 x2 x3 = fRootLLLL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold fRootLLL fRootLLLL
      ring
    have geq : gRootLLL x0 x1 x2 x3 = gRootLLLL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold gRootLLL gRootLLLL
      ring
    rw [feq, geq]
    apply checkRootLLLL <;> linarith
  · have feq : fRootLLL x0 x1 x2 x3 = fRootLLLR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold fRootLLL fRootLLLR
      ring
    have geq : gRootLLL x0 x1 x2 x3 = gRootLLLR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold gRootLLL gRootLLLR
      ring
    rw [feq, geq]
    apply checkRootLLLR <;> linarith

def fRootLLR (x0 x1 x2 x3 : ℝ) :=
    (1184052505/172808693 : ℝ) * x0^3 +
    (14794341101/172808693 : ℝ) * x0^2 * x1 +
    (5759713661/172808693 : ℝ) * x0^2 * x2 +
    (18258346655/172808693 : ℝ) * x0^2 * x3 +
    (7066170069/172808693 : ℝ) * x0 * x1^2 +
    (23372811066/172808693 : ℝ) * x0 * x1 * x2 +
    (16350044435/172808693 : ℝ) * x0 * x1 * x3 +
    (9330147601/172808693 : ℝ) * x0 * x2^2 +
    (31679748420/172808693 : ℝ) * x0 * x2 * x3 +
    (3488338550/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (5094453544/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (10095204649/172808693 : ℝ) * x1 * x2^2 +
    (13733633830/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (4342662134/172808693 : ℝ) * x2^3 +
    (13824998540/172808693 : ℝ) * x2^2 * x3 +
    (2980596700/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRootLLR (x0 x1 x2 x3 : ℝ) :=
    (1142168890/172808693 : ℝ) * x0^3 +
    (12634077314/172808693 : ℝ) * x0^2 * x1 +
    (3540812813/172808693 : ℝ) * x0^2 * x2 +
    (16694691695/172808693 : ℝ) * x0^2 * x3 +
    (3554151389/172808693 : ℝ) * x0 * x1^2 +
    (14202471124/172808693 : ℝ) * x0 * x1 * x2 +
    (13743952835/172808693 : ℝ) * x0 * x1 * x3 +
    (3655072893/172808693 : ℝ) * x0 * x2^2 +
    (27510001860/172808693 : ℝ) * x0 * x2 * x3 +
    (3488338550/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (-491269452/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (3093505217/172808693 : ℝ) * x1 * x2^2 +
    (10606323910/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (1533047190/172808693 : ℝ) * x2^3 +
    (11740125260/172808693 : ℝ) * x2^2 * x3 +
    (2980596700/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

theorem checkRootLLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLLR x0 x1 x2 x3 ∨ 0 ≤ gRootLLR x0 x1 x2 x3 := by
  left
  unfold fRootLLR
  positivity

theorem checkRootLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLL x0 x1 x2 x3 ∨ 0 ≤ gRootLL x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have feq : fRootLL x0 x1 x2 x3 = fRootLLL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold fRootLL fRootLLL
      ring
    have geq : gRootLL x0 x1 x2 x3 = gRootLLL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold gRootLL gRootLLL
      ring
    rw [feq, geq]
    apply checkRootLLL <;> linarith
  · have feq : fRootLL x0 x1 x2 x3 = fRootLLR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold fRootLL fRootLLR
      ring
    have geq : gRootLL x0 x1 x2 x3 = gRootLLR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold gRootLL gRootLLR
      ring
    rw [feq, geq]
    apply checkRootLLR <;> linarith

def fRootLR (x0 x1 x2 x3 : ℝ) :=
    (4342662134/172808693 : ℝ) * x0^3 +
    (10095204649/172808693 : ℝ) * x0^2 * x1 +
    (16725825203/172808693 : ℝ) * x0^2 * x2 +
    (13824998540/172808693 : ℝ) * x0^2 * x3 +
    (5094453544/172808693 : ℝ) * x0 * x1^2 +
    (17008007530/172808693 : ℝ) * x0 * x1 * x2 +
    (13733633830/172808693 : ℝ) * x0 * x1 * x3 +
    (20551068865/172808693 : ℝ) * x0 * x2^2 +
    (23620245740/172808693 : ℝ) * x0 * x2 * x3 +
    (2980596700/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (3122737019/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (8429537565/172808693 : ℝ) * x1 * x2^2 +
    (11117223225/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (7756081485/172808693 : ℝ) * x2^3 +
    (10198843975/172808693 : ℝ) * x2^2 * x3 +
    (2472854850/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRootLR (x0 x1 x2 x3 : ℝ) :=
    (1533047190/172808693 : ℝ) * x0^3 +
    (3093505217/172808693 : ℝ) * x0^2 * x1 +
    (5543210247/172808693 : ℝ) * x0^2 * x2 +
    (11740125260/172808693 : ℝ) * x0^2 * x3 +
    (-491269452/172808693 : ℝ) * x0 * x1^2 +
    (-1828450256/172808693 : ℝ) * x0 * x1 * x2 +
    (10606323910/172808693 : ℝ) * x0 * x1 * x3 +
    (7317087521/172808693 : ℝ) * x0 * x2^2 +
    (19450499180/172808693 : ℝ) * x0 * x2 * x3 +
    (2980596700/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (-4536690293/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (-3396844066/172808693 : ℝ) * x1 * x2^2 +
    (7468694985/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (3583542684/172808693 : ℝ) * x2^3 +
    (8635189015/172808693 : ℝ) * x2^2 * x3 +
    (2472854850/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

theorem checkRootLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLR x0 x1 x2 x3 ∨ 0 ≤ gRootLR x0 x1 x2 x3 := by
  left
  unfold fRootLR
  positivity

theorem checkRootL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootL x0 x1 x2 x3 ∨ 0 ≤ gRootL x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have feq : fRootL x0 x1 x2 x3 = fRootLL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold fRootL fRootLL
      ring
    have geq : gRootL x0 x1 x2 x3 = gRootLL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold gRootL gRootLL
      ring
    rw [feq, geq]
    apply checkRootLL <;> linarith
  · have feq : fRootL x0 x1 x2 x3 = fRootLR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold fRootL fRootLR
      ring
    have geq : gRootL x0 x1 x2 x3 = gRootLR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold gRootL gRootLR
      ring
    rw [feq, geq]
    apply checkRootLR <;> linarith

def fRootR (x0 x1 x2 x3 : ℝ) :=
    (7756081485/172808693 : ℝ) * x0^3 +
    (8429537565/172808693 : ℝ) * x0^2 * x1 +
    (25985420045/172808693 : ℝ) * x0^2 * x2 +
    (10198843975/172808693 : ℝ) * x0^2 * x3 +
    (3122737019/172808693 : ℝ) * x0 * x1^2 +
    (16710142730/172808693 : ℝ) * x0 * x1 * x2 +
    (11117223225/172808693 : ℝ) * x0 * x1 * x3 +
    (27594527563/172808693 : ℝ) * x0 * x2^2 +
    (17175130160/172808693 : ℝ) * x0 * x2 * x3 +
    (2472854850/172808693 : ℝ) * x0 * x3^2 +
    (652662723/172808693 : ℝ) * x1^3 +
    (1151020494/172808693 : ℝ) * x1^2 * x2 +
    (3255442780/172808693 : ℝ) * x1^2 * x3 +
    (9797339849/172808693 : ℝ) * x1 * x2^2 +
    (8500812620/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (8953364692/172808693 : ℝ) * x2^3 +
    (7379882960/172808693 : ℝ) * x2^2 * x3 +
    (1965113000/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

def gRootR (x0 x1 x2 x3 : ℝ) :=
    (3583542684/172808693 : ℝ) * x0^3 +
    (-3396844066/172808693 : ℝ) * x0^2 * x1 +
    (14184168583/172808693 : ℝ) * x0^2 * x2 +
    (8635189015/172808693 : ℝ) * x0^2 * x3 +
    (-4536690293/172808693 : ℝ) * x0 * x1^2 +
    (-11758926008/172808693 : ℝ) * x0 * x1 * x2 +
    (7468694985/172808693 : ℝ) * x0 * x1 * x3 +
    (19277372371/172808693 : ℝ) * x0 * x2^2 +
    (15090256880/172808693 : ℝ) * x0 * x2 * x3 +
    (2472854850/172808693 : ℝ) * x0 * x3^2 +
    (-740975785/172808693 : ℝ) * x1^3 +
    (-8582111134/172808693 : ℝ) * x1^2 * x2 +
    (2213006140/172808693 : ℝ) * x1^2 * x3 +
    (-6836970535/172808693 : ℝ) * x1 * x2^2 +
    (4331066060/172808693 : ℝ) * x1 * x2 * x3 +
    (1416440150/172808693 : ℝ) * x1 * x3^2 +
    (8953364692/172808693 : ℝ) * x2^3 +
    (7379882960/172808693 : ℝ) * x2^2 * x3 +
    (1965113000/172808693 : ℝ) * x2 * x3^2 +
    (170352000/172808693 : ℝ) * x3^3

theorem checkRootR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootR x0 x1 x2 x3 ∨ 0 ≤ gRootR x0 x1 x2 x3 := by
  left
  unfold fRootR
  positivity

theorem checkRoot (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRoot x0 x1 x2 x3 ∨ 0 ≤ gRoot x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have feq : fRoot x0 x1 x2 x3 = fRootL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold fRoot fRootL
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold gRoot gRootL
      ring
    rw [feq, geq]
    apply checkRootL <;> linarith
  · have feq : fRoot x0 x1 x2 x3 = fRootR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold fRoot fRootR
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold gRoot gRootR
      ring
    rw [feq, geq]
    apply checkRootR <;> linarith

theorem lower : Ratio.Holds (1037/10 : ℝ) := by
  intro x0 x1 x2 e h0 h1 h2 he hf hg
  by_contra! bad
  let r := (1037/10 : ℝ)*e-((48 : ℝ)*e+((1 : ℝ)*x0 + (2 : ℝ)*x1 + (2 : ℝ)*x2))
  have hr : 0 ≤ r := by unfold r; linarith
  have ok := checkRoot x0 x1 x2 r h0 h1 h2 hr
  have feq : fRoot x0 x1 x2 r = PlaneLimit.cubic x0 x1 x2 e := by
    unfold fRoot r PlaneLimit.cubic
    ring
  have geq : gRoot x0 x1 x2 r = Ratio.secondCost x0 x1 x2 e := by
    unfold gRoot r Ratio.secondCost
    unfold PlaneLimit.cubic
    ring
  rw [feq,geq] at ok
  exact ok.elim (not_le.mpr hf) (not_le.mpr hg)

theorem physical : ∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → (1037/10 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → (1037/10 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) := by
  intro v a c hp hc he
  exact ⟨fun h => Ratio.fromSign lower hp hc h he,
    fun b h => Ratio.fromSlice lower hp hc b h he⟩

theorem upper : ¬ Ratio.Holds (522/5 : ℝ) := by
  intro hm
  have hf : PlaneLimit.cubic (4 : ℝ) (0 : ℝ) (1 : ℝ) (5/47 : ℝ) < 0 := by norm_num [PlaneLimit.cubic]
  have hg : Ratio.secondCost (4 : ℝ) (0 : ℝ) (1 : ℝ) (5/47 : ℝ) < 0 := by norm_num [Ratio.secondCost,PlaneLimit.cubic]
  have bad := hm (4 : ℝ) (0 : ℝ) (1 : ℝ) (5/47 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hg
  norm_num at bad

theorem constraints :
    (Ratio.Holds (1037/10 : ℝ)) ∧
    (∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → (1037/10 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → (1037/10 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c)) ∧
    (¬ Ratio.Holds (522/5 : ℝ)) :=
  ⟨lower, physical, upper⟩

end Generated

#print axioms Generated.constraints
#print axioms PlaneContraction.square
#print axioms PlaneContraction.derivs
#print axioms PlaneContraction.volEq
#print axioms PlaneContraction.blockEq
#print axioms PlaneContraction.periods
#print axioms PlaneContraction.compareBlock
#print axioms PlaneContraction.sumBound
#print axioms PlaneContraction.commute
#print axioms PlaneContraction.energy
#print axioms PlaneContraction.shiftEnergy
#print axioms PlaneContraction.majorant
#print axioms PlaneContraction.zero
#print axioms PlaneContraction.derivative
#print axioms PlaneContraction.tangent
#print axioms PlaneContraction.complete
#print axioms PlaneContraction.discriminant
#print axioms PlaneContraction.matrix
#print axioms PlaneContraction.identity
#print axioms PlaneContraction.restriction
#print axioms PlaneContraction.sum_eq
#print axioms PlaneContraction.small
#print axioms PlaneContraction.coupled
#print axioms PlaneContraction.variation
#print axioms PlaneContraction.compare
#print axioms PlaneContraction.stress
#print axioms PlaneContraction.secondBound
#print axioms PlaneContraction.strict
#print axioms PlaneContraction.paired
#print axioms PlaneContraction.sliceState
#print axioms PlaneLimit.condition
#print axioms PlaneLimit.result
#print axioms PlaneLimit.restricted
#print axioms PlaneLimit.fromSlice
#print axioms PlaneLimit.fromSign
#print axioms Ratio.lower
#print axioms Ratio.both
#print axioms Ratio.reduced
#print axioms Ratio.fromSlice
#print axioms Ratio.fromSign
#print axioms Ratio.monotone
#print axioms Ratio.pathOutside
