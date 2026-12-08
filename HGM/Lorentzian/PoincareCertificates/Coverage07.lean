import HGM.Lorentzian.PoincareCertificates.DataVecs
import HGM.Lorentzian.PoincareCertificates.DataCycles

noncomputable section

open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PoincareCertFast

namespace HGM.Lorentzian.PoincareCertificates

private abbrev cw := CovWitness.mk

private def c_860_c0 : List CovWitness := [cw 0 8974 0 0 4419 2,cw 2 4219 1 0 8858 2,cw 2 4419 1 2 8974 1,cw 2 8700 2 0 3942 2,cw 0 8523 2 2 8971 1,cw 0 8501 2 2 8970 1,cw 0 8975 0 0 4102 2,cw 2 4242 1 0 8871 2,cw 2 4102 1 2 8975 1,cw 0 8763 2 2 8972 1,cw 0 8841 2 2 8973 1,cw 0 2463 2 2 8969 1]
private def c_860 : List (List CovWitness) := [c_860_c0]
private def c_861_c0 : List CovWitness := [cw 2 4414 1 0 8860 2,cw 0 7348 2 0 8886 2,cw 0 8524 2 2 8976 1,cw 2 1225 2 0 1246 2,cw 2 4243 1 0 8873 2,cw 2 4090 1 0 8870 2,cw 0 8764 2 2 8977 1,cw 2 734 2 0 743 2,cw 2 8898 2 0 8899 2]
private def c_861 : List (List CovWitness) := [c_861_c0]
private def c_862_c0 : List CovWitness := [cw 0 4430 2 0 8988 0,cw 0 8978 0 0 4234 2,cw 2 5699 1 0 8991 2,cw 0 8979 0 0 4118 2,cw 2 2031 1 0 8875 2,cw 0 8980 0 0 4432 2,cw 0 885 2 2 890 2,cw 0 2512 2 0 8982 2]
private def c_862 : List (List CovWitness) := [c_862_c0]
private def c_863_c0 : List CovWitness := [cw 0 8547 1 0 4079 2]
private def c_863 : List (List CovWitness) := [c_863_c0]
private def c_864_c0 : List CovWitness := [cw 0 2841 1 0 2601 1,cw 0 2997 1 0 2625 1,cw 0 2633 1 0 2618 1,cw 0 2955 1 0 2619 1,cw 0 2864 1 0 2620 1,cw 0 3291 1 0 2621 1,cw 2 5515 2 0 2609 1,cw 0 3236 1 0 2600 1,cw 0 3170 1 0 2626 1,cw 0 8981 0 0 2627 1,cw 2 5190 2 0 2607 1]
private def c_864 : List (List CovWitness) := [c_864_c0]
private def c_865_c0 : List CovWitness := [cw 0 4412 2 0 8811 1,cw 2 1176 2 0 1177 2,cw 0 7908 2 1 8812 1,cw 0 5427 2 0 4382 2]
private def c_865 : List (List CovWitness) := [c_865_c0]
private def c_866_c0 : List CovWitness := [cw 2 7237 1 1 8861 2,cw 0 7350 2 0 8888 2,cw 0 7243 2 0 9019 2,cw 0 8504 2 0 9013 2,cw 0 8814 1 0 4084 2,cw 0 7940 2 1 8872 2,cw 0 8805 1 0 9009 2,cw 0 8765 2 0 8996 2]
private def c_866 : List (List CovWitness) := [c_866_c0]
private def c_867 : List (List CovWitness) := []
private def c_868_c0 : List CovWitness := [cw 0 2827 1 0 2503 1,cw 0 2464 1 0 2482 1,cw 0 2743 1 0 2489 1,cw 2 941 2 0 942 2,cw 0 2815 1 0 2494 1,cw 0 2934 1 0 2506 1,cw 0 2850 1 0 2507 1,cw 2 45 2 0 46 2,cw 0 2791 1 0 2497 1,cw 0 3295 1 0 2510 1,cw 0 2377 1 0 2496 1,cw 0 8982 0 0 2512 1,cw 0 8983 0 0 2511 1,cw 2 1815 2 0 2475 1,cw 0 2596 2 0 2478 1,cw 2 4930 2 0 2484 1]
private def c_868 : List (List CovWitness) := [c_868_c0]
private def c_869_c0 : List CovWitness := [cw 2 8524 1 1 8976 2,cw 2 8501 1 0 8970 2,cw 0 8984 0 0 4229 2,cw 0 7353 2 0 8885 2,cw 2 1269 2 0 1268 2,cw 2 8537 1 1 9024 2,cw 0 8798 2 0 8941 2,cw 0 7873 1 0 8995 2,cw 2 812 2 0 815 2,cw 2 8531 1 1 8985 2]
private def c_869 : List (List CovWitness) := [c_869_c0]
private def c_870_c0 : List CovWitness := [cw 2 8837 1 0 8866 2,cw 0 8986 0 1 8954 2,cw 0 7217 1 1 8964 2,cw 0 8529 2 0 8994 2,cw 0 8769 2 0 8999 2,cw 0 4428 2 1 9022 2,cw 2 8962 2 1 8963 2]
private def c_870 : List (List CovWitness) := [c_870_c0]
private def c_871_c0 : List CovWitness := [cw 2 2348 1 2 5718 1,cw 2 5568 1 2 5722 1,cw 2 5314 1 2 5709 1,cw 2 5700 1 2 5715 1,cw 2 2030 1 2 5712 1,cw 0 5655 2 0 4471 2,cw 0 3381 2 2 5706 1,cw 2 5316 1 2 5719 1,cw 2 5195 2 2 5708 1]
private def c_871 : List (List CovWitness) := [c_871_c0]
private def c_872_c0 : List CovWitness := [cw 0 2546 1 0 2834 1,cw 0 2814 1 0 2835 1,cw 0 2933 1 0 2844 1,cw 2 947 2 0 948 2,cw 0 2519 1 0 2837 1,cw 0 2790 1 0 2836 1,cw 2 4763 2 0 2828 1]
private def c_872 : List (List CovWitness) := [c_872_c0]
private def c_873_c0 : List CovWitness := [cw 0 4225 1 0 4250 1,cw 0 8949 1 0 4263 1,cw 0 4245 1 0 4256 1,cw 0 4097 1 0 4257 1,cw 0 8945 1 0 4265 1,cw 0 8829 2 0 4258 1]
private def c_873 : List (List CovWitness) := [c_873_c0]
private def c_874_c0 : List CovWitness := [cw 0 2357 1 0 2445 1,cw 0 5566 1 0 2456 1,cw 0 2735 1 0 2455 1,cw 0 5131 1 0 2469 1,cw 0 2801 1 0 2470 1,cw 0 2039 1 0 2454 1,cw 0 5073 1 0 2473 1,cw 0 2796 1 0 2474 1,cw 2 43 2 0 39 2,cw 2 1814 2 0 2440 1,cw 0 2477 2 0 2442 1,cw 2 2157 2 0 2441 1]
private def c_874 : List (List CovWitness) := [c_874_c0]
private def c_875_c0 : List CovWitness := [cw 0 5565 1 0 2345 1,cw 0 5165 1 0 2358 1,cw 0 5129 1 0 2340 1,cw 0 5697 1 0 2337 1,cw 0 2042 1 0 2343 1,cw 0 5080 1 0 2334 1,cw 0 5183 1 0 2365 1,cw 0 1978 1 0 2347 1,cw 0 8990 0 0 2367 1,cw 2 5189 2 0 2328 1,cw 2 2156 2 0 2318 1,cw 0 3371 2 0 2323 1]
private def c_875 : List (List CovWitness) := [c_875_c0]
private def c_876_c0 : List CovWitness := [cw 0 4408 2 1 8513 1,cw 2 7947 1 1 8525 1,cw 0 8992 0 1 8526 1,cw 2 1128 2 0 1129 2,cw 0 8993 0 1 8527 1,cw 2 7872 1 1 8528 1,cw 0 8994 0 1 8529 1,cw 0 7297 2 1 8515 1,cw 2 502 2 0 503 2,cw 0 8511 1 0 8520 1,cw 2 2186 2 0 4191 2]
private def c_876 : List (List CovWitness) := [c_876_c0]
private def c_877_c0 : List CovWitness := [cw 0 4409 2 0 8754 1,cw 2 7239 1 1 8761 1,cw 0 8774 2 1 8757 1,cw 0 8996 0 1 8765 1,cw 0 8018 2 1 8756 1,cw 0 8997 0 0 8767 1,cw 2 1171 2 0 1250 2,cw 0 8998 0 1 8766 1,cw 0 7298 2 1 8755 1,cw 0 8999 0 0 8769 1,cw 2 606 2 0 774 2,cw 0 9000 0 1 8768 1,cw 2 7300 1 1 8759 1]
private def c_877 : List (List CovWitness) := [c_877_c0]
private def c_878_c0 : List CovWitness := [cw 0 4388 2 0 4203 1,cw 0 8011 2 0 4214 1,cw 0 8984 1 0 4229 1,cw 0 7900 2 0 4211 1,cw 2 986 2 0 987 2,cw 0 4101 1 0 4215 1,cw 0 7291 2 0 4208 1,cw 0 8952 1 0 4232 1,cw 2 125 2 0 904 2,cw 2 5191 2 0 4205 1,cw 0 8978 1 0 4234 1]
private def c_878 : List (List CovWitness) := [c_878_c0]
private def c_879_c0 : List CovWitness := [cw 0 4316 1 0 3832 2,cw 2 988 2 0 991 2]
private def c_879 : List (List CovWitness) := [c_879_c0]
private def c_880_c0 : List CovWitness := [cw 0 3018 1 0 3009 1,cw 0 3203 1 0 3003 1,cw 0 2954 1 0 3005 1,cw 0 2037 1 0 3006 1,cw 0 3267 1 0 3010 1,cw 2 954 2 0 958 2]
private def c_880 : List (List CovWitness) := [c_880_c0]
private def c_881 : List (List CovWitness) := []
private def c_882 : List (List CovWitness) := []
private def c_883_c0 : List CovWitness := [cw 0 7968 1 0 4404 2,cw 0 7846 1 0 7918 1,cw 0 9003 0 0 4111 2,cw 0 396 2 2 838 2]
private def c_883 : List (List CovWitness) := [c_883_c0]
private def c_884_c0 : List CovWitness := [cw 0 7850 1 0 7969 1,cw 2 8443 2 0 3900 2,cw 2 1087 2 0 1285 2]
private def c_884 : List (List CovWitness) := [c_884_c0]
private def c_885_c0 : List CovWitness := [cw 2 5516 1 0 4392 2,cw 0 8508 2 0 9016 2,cw 2 2041 1 0 9004 2,cw 2 1314 2 0 1316 2,cw 2 887 2 0 896 2,cw 0 4431 2 0 9023 2,cw 0 2367 2 0 8990 2,cw 0 2775 2 0 8938 2,cw 2 5353 1 0 8987 2]
private def c_885 : List (List CovWitness) := [c_885_c0]
private def c_886_c0 : List CovWitness := [cw 2 8449 2 0 3896 2,cw 2 4099 1 0 9005 2,cw 0 757 2 2 756 2]
private def c_886 : List (List CovWitness) := [c_886_c0]
private def c_887_c0 : List CovWitness := [cw 0 4338 1 0 4346 1,cw 0 4320 1 0 4344 1,cw 0 4100 1 0 4348 1,cw 0 4332 1 0 4347 1]
private def c_887 : List (List CovWitness) := [c_887_c0]
private def c_888_c0 : List CovWitness := [cw 0 8505 2 0 9012 2,cw 0 9007 0 0 4107 2,cw 2 1262 2 0 1133 2,cw 0 799 2 2 507 2,cw 2 1863 2 0 3985 2]
private def c_888 : List (List CovWitness) := [c_888_c0]
private def c_889_c0 : List CovWitness := [cw 0 8487 2 2 5519 1,cw 0 2609 2 2 5515 1]
private def c_889 : List (List CovWitness) := [c_889_c0]
private def c_890 : List (List CovWitness) := []
private def c_891_c0 : List CovWitness := [cw 2 7238 1 1 8839 1,cw 0 8793 2 1 8835 1,cw 0 8823 2 1 8836 1,cw 2 8744 2 0 4147 2,cw 2 7219 1 1 8834 1,cw 0 8021 2 0 8832 1,cw 0 9010 0 0 4104 2,cw 0 8039 2 1 8833 1,cw 0 9011 0 1 8843 1,cw 0 7299 2 0 8831 1,cw 0 7259 2 1 8830 1,cw 2 7301 1 1 8842 1,cw 0 4258 2 1 8829 1,cw 0 2457 2 1 8828 1]
private def c_891 : List (List CovWitness) := [c_891_c0]
private def c_892_c0 : List CovWitness := [cw 2 8864 2 0 8497 1,cw 0 8792 2 0 8495 1,cw 2 7946 1 0 8496 1,cw 2 7849 1 0 8493 1,cw 0 8037 2 0 8492 1,cw 0 8017 2 0 8491 1,cw 0 8534 1 1 4077 2,cw 0 9014 0 1 4333 2,cw 0 7256 2 0 8488 1,cw 2 7871 1 0 8506 1,cw 0 7296 2 0 8489 1,cw 0 9015 0 0 8507 1,cw 0 9016 0 0 8508 1,cw 2 5519 2 0 8487 1,cw 2 3242 2 1 8486 1]
private def c_892 : List (List CovWitness) := [c_892_c0]
private def c_893_c0 : List CovWitness := [cw 0 9019 0 1 7243 1,cw 0 8772 2 1 7234 1,cw 2 8846 2 0 7236 1,cw 2 8809 1 1 7247 1,cw 0 7902 2 1 7228 1,cw 0 9020 0 1 7245 1,cw 2 1057 2 0 1287 2,cw 2 8109 2 0 7230 1,cw 0 7368 1 0 7252 1,cw 2 8779 1 1 7250 1,cw 2 8804 1 1 7251 1,cw 0 7294 2 1 7225 1,cw 0 9021 0 1 7249 1,cw 2 325 2 0 864 2,cw 2 7419 2 0 7227 1,cw 2 3662 2 1 7223 1]
private def c_893 : List (List CovWitness) := [c_893_c0]
private def c_894_c0 : List CovWitness := [cw 0 8811 2 0 4412 1,cw 0 8013 2 0 4405 1,cw 0 7932 2 0 4402 1,cw 0 4236 1 0 4040 2,cw 2 994 2 0 982 2,cw 0 8944 1 0 4427 1,cw 0 7293 2 0 4397 1,cw 2 5084 2 0 4390 1,cw 0 8980 1 0 4432 1,cw 2 5516 2 0 4392 1,cw 0 9023 0 0 4431 1]
private def c_894 : List (List CovWitness) := [c_894_c0]
private def c_895_c0 : List CovWitness := [cw 0 3229 1 0 3022 1,cw 0 3213 1 0 3026 1,cw 2 8440 2 0 3027 1,cw 2 955 2 0 963 2,cw 0 3034 1 0 3015 1,cw 0 3243 1 0 3030 1,cw 0 3191 1 0 3028 1]
private def c_895 : List (List CovWitness) := [c_895_c0]
private def c_896_c0 : List CovWitness := [cw 2 817 2 0 403 2,cw 0 9025 0 0 8953 2,cw 0 7847 1 0 8965 2,cw 0 8526 2 0 8992 2,cw 0 7910 2 1 8874 2,cw 0 8826 2 0 8937 2,cw 0 8767 2 0 8997 2]
private def c_896 : List (List CovWitness) := [c_896_c0]
private def c_897_c0 : List CovWitness := [cw 2 1255 2 0 1257 2,cw 2 789 2 0 788 2]
private def c_897 : List (List CovWitness) := [c_897_c0]
private def c_898_c0 : List CovWitness := [cw 2 1280 2 0 1282 2,cw 2 832 2 0 831 2]
private def c_898 : List (List CovWitness) := [c_898_c0]
private def c_899_c0 : List CovWitness := [cw 2 867 2 1 866 2,cw 0 868 2 3 869 2]
private def c_899 : List (List CovWitness) := [c_899_c0]
private def c_900 : List (List CovWitness) := []
private def c_901_c0 : List CovWitness := [cw 0 9027 0 0 7974 1]
private def c_901 : List (List CovWitness) := [c_901_c0]
private def c_902 : List (List CovWitness) := []
private def c_903 : List (List CovWitness) := []
private def c_904_c0 : List CovWitness := [cw 2 7136 1 2 7127 1]
private def c_904 : List (List CovWitness) := [c_904_c0]
private def c_905 : List (List CovWitness) := []
private def c_906_c0 : List CovWitness := [cw 2 770 2 0 771 2]
private def c_906 : List (List CovWitness) := [c_906_c0]
private def c_907_c0 : List CovWitness := [cw 0 4032 1 0 8122 2,cw 0 4074 1 0 8344 2,cw 0 4123 1 0 8594 2]
private def c_907 : List (List CovWitness) := [c_907_c0]
private def c_908_c0 : List CovWitness := [cw 2 8205 2 0 8206 2,cw 2 7703 2 0 8348 2]
private def c_908 : List (List CovWitness) := [c_908_c0]
private def c_909_c0 : List CovWitness := [cw 2 7691 2 0 8350 2,cw 2 6238 2 0 8252 2,cw 2 6666 2 0 8608 2]
private def c_909 : List (List CovWitness) := [c_909_c0]
private def c_910_c0 : List CovWitness := [cw 2 5172 1 2 5561 1,cw 2 5729 1 2 5554 1,cw 2 5140 1 2 5551 1,cw 2 2541 1 2 5574 1,cw 2 5739 1 2 5548 1,cw 2 2043 1 2 5575 1,cw 2 5068 1 2 5547 1,cw 2 6184 2 2 5543 1,cw 2 1980 1 2 5577 1,cw 0 5612 2 2 5542 1,cw 0 2871 2 2 5540 1,cw 2 5348 1 2 5581 1]
private def c_910 : List (List CovWitness) := [c_910_c0]
private def c_911_c0 : List CovWitness := [cw 0 9028 0 0 9039 0,cw 2 7877 2 1 9042 0,cw 0 8438 2 2 8665 2,cw 0 9029 0 0 9057 0,cw 2 7276 2 1 7275 2,cw 0 8693 2 2 8694 2,cw 0 7304 1 2 9058 2,cw 2 859 2 0 862 2,cw 2 1301 2 0 1058 2]
private def c_911 : List (List CovWitness) := [c_911_c0]
private def c_912_c0 : List CovWitness := [cw 0 8433 2 2 8663 2,cw 2 7876 2 0 9040 0,cw 0 8687 2 2 8688 2,cw 2 6804 2 0 6730 2,cw 2 7274 2 0 7273 2,cw 0 9030 0 2 9045 1]
private def c_912 : List (List CovWitness) := [c_912_c0]
private def c_913_c0 : List CovWitness := [cw 2 5126 1 2 5161 1,cw 2 2025 1 2 5168 1,cw 2 5071 1 2 5162 1,cw 2 5176 1 2 5159 1,cw 0 2120 2 2 5154 1,cw 2 5354 1 2 5157 1]
private def c_913 : List (List CovWitness) := [c_913_c0]
private def c_914_c0 : List CovWitness := [cw 0 8437 2 2 8667 2,cw 0 8692 2 2 8689 2,cw 2 6813 2 1 6811 2,cw 0 7294 1 0 7225 2]
private def c_914 : List (List CovWitness) := [c_914_c0]
private def c_915_c0 : List CovWitness := [cw 0 8429 2 2 8658 2]
private def c_915 : List (List CovWitness) := [c_915_c0]
private def c_916_c0 : List CovWitness := [cw 2 7755 2 0 6963 2,cw 0 7868 1 0 7945 1,cw 2 6732 2 0 6802 2,cw 0 8668 2 0 7944 1]
private def c_916 : List (List CovWitness) := [c_916_c0]
private def c_917_c0 : List CovWitness := [cw 2 7771 2 0 6947 2,cw 0 8733 2 2 8725 2,cw 2 6797 2 0 6764 2,cw 0 8683 2 2 8682 2]
private def c_917 : List (List CovWitness) := [c_917_c0]
private def c_918_c0 : List CovWitness := [cw 2 7768 2 0 6957 2,cw 2 4084 1 2 8814 2,cw 0 8731 2 2 8730 2,cw 2 6789 2 0 6790 2,cw 2 737 2 0 739 2]
private def c_918 : List (List CovWitness) := [c_918_c0]
private def c_919_c0 : List CovWitness := [cw 2 5691 1 2 5310 1,cw 2 5181 1 2 5313 1,cw 2 197 2 0 199 2,cw 2 5049 2 2 5309 1]
private def c_919 : List (List CovWitness) := [c_919_c0]
private def c_920_c0 : List CovWitness := [cw 2 7776 2 0 6967 2,cw 2 2026 1 2 8815 2,cw 0 8891 2 0 7357 2]
private def c_920 : List (List CovWitness) := [c_920_c0]
private def c_921_c0 : List CovWitness := [cw 0 2784 1 0 2736 1,cw 0 2375 1 0 2738 1,cw 2 944 2 0 1325 2]
private def c_921 : List (List CovWitness) := [c_921_c0]
private def c_922_c0 : List CovWitness := [cw 0 2821 1 0 3449 1,cw 2 965 2 0 1323 2]
private def c_922 : List (List CovWitness) := [c_922_c0]
private def c_923_c0 : List CovWitness := [cw 0 8431 2 2 8662 2,cw 2 6798 2 0 6763 2,cw 0 8684 2 2 8681 2]
private def c_923 : List (List CovWitness) := [c_923_c0]
private def c_924_c0 : List CovWitness := [cw 0 75 2 2 74 2,cw 0 3270 1 0 3226 1,cw 2 76 2 0 77 2,cw 0 3185 1 0 3227 1]
private def c_924 : List (List CovWitness) := [c_924_c0]
private def c_925 : List (List CovWitness) := []
private def c_926_c0 : List CovWitness := [cw 0 4063 1 0 4029 1]
private def c_926 : List (List CovWitness) := [c_926_c0]
private def c_927_c0 : List CovWitness := [cw 2 7559 2 0 7561 2]
private def c_927 : List (List CovWitness) := [c_927_c0]
private def c_928_c0 : List CovWitness := [cw 2 7545 2 0 7547 2]
private def c_928 : List (List CovWitness) := [c_928_c0]
private def c_929_c0 : List CovWitness := [cw 2 8610 2 0 6693 2,cw 2 7585 2 0 7586 2,cw 2 7364 2 2 8845 2,cw 2 6136 2 0 6137 2,cw 2 6640 2 0 8657 2,cw 2 6816 2 0 6818 2,cw 2 3535 2 0 6267 2]
private def c_929 : List (List CovWitness) := [c_929_c0]
private def c_930_c0 : List CovWitness := [cw 2 7569 2 0 7571 2,cw 2 6118 2 0 6119 2]
private def c_930 : List (List CovWitness) := [c_930_c0]
private def c_931_c0 : List CovWitness := [cw 2 5736 1 2 5728 1,cw 2 5940 2 2 5725 1]
private def c_931 : List (List CovWitness) := [c_931_c0]
private def c_932_c0 : List CovWitness := [cw 2 8609 2 0 6688 2,cw 2 7580 2 0 7583 2,cw 2 7363 2 2 8844 2,cw 2 6129 2 0 6130 2,cw 2 3534 2 0 6266 2]
private def c_932 : List (List CovWitness) := [c_932_c0]
private def c_933_c0 : List CovWitness := [cw 2 6140 2 0 6141 2]
private def c_933 : List (List CovWitness) := [c_933_c0]
private def c_934_c0 : List CovWitness := [cw 0 8592 2 2 8591 2,cw 2 6138 2 0 6139 2,cw 0 8373 2 2 8372 2]
private def c_934 : List (List CovWitness) := [c_934_c0]
private def c_935_c0 : List CovWitness := [cw 0 8589 2 2 8588 2,cw 0 8370 2 2 8369 2]
private def c_935 : List (List CovWitness) := [c_935_c0]
private def c_936_c0 : List CovWitness := [cw 2 7923 2 1 7213 1,cw 0 9031 0 1 7222 1,cw 2 6933 2 0 7212 1,cw 0 7303 1 0 7218 1,cw 2 4059 2 0 7211 1]
private def c_936 : List (List CovWitness) := [c_936_c0]
private def c_937_c0 : List CovWitness := [cw 2 8555 2 0 7843 1,cw 2 7780 2 0 7809 2,cw 2 7924 2 0 7837 1,cw 2 8001 2 0 7840 1,cw 2 6937 2 0 7773 2,cw 0 4678 2 0 7836 1,cw 0 9034 0 0 7854 1]
private def c_937 : List (List CovWitness) := [c_937_c0]
private def c_938_c0 : List CovWitness := [cw 0 4330 1 0 4337 1]
private def c_938 : List (List CovWitness) := [c_938_c0]
private def c_939_c0 : List CovWitness := [cw 0 8554 2 2 8553 2,cw 0 8405 2 2 8406 2,cw 0 2105 2 2 8509 2]
private def c_939 : List (List CovWitness) := [c_939_c0]
private def c_940_c0 : List CovWitness := [cw 0 4890 2 0 7912 1]
private def c_940 : List (List CovWitness) := [c_940_c0]
private def c_941_c0 : List CovWitness := [cw 2 4107 1 2 9007 1,cw 0 1744 2 2 8463 2]
private def c_941 : List (List CovWitness) := [c_941_c0]
private def c_942_c0 : List CovWitness := [cw 0 4292 1 2 8379 2]
private def c_942 : List (List CovWitness) := [c_942_c0]
private def c_943_c0 : List CovWitness := [cw 0 3178 1 0 2635 1]
private def c_943 : List (List CovWitness) := [c_943_c0]
private def c_944_c0 : List CovWitness := [cw 0 4078 1 0 4319 1,cw 0 4328 1 0 4317 1,cw 0 4300 1 0 4318 1]
private def c_944 : List (List CovWitness) := [c_944_c0]
private def c_945_c0 : List CovWitness := [cw 0 2020 1 0 3211 1,cw 0 3271 1 0 3208 1,cw 0 2649 1 0 3216 1,cw 0 3040 1 0 3204 1,cw 2 959 2 0 961 2,cw 0 3182 1 0 3210 1]
private def c_945 : List (List CovWitness) := [c_945_c0]
private def c_946_c0 : List CovWitness := [cw 0 2022 1 2 8551 2,cw 0 3274 1 2 8377 2,cw 2 1326 2 0 956 2,cw 0 3242 1 2 8486 2]
private def c_946 : List (List CovWitness) := [c_946_c0]
private def c_947_c0 : List CovWitness := [cw 2 6539 2 0 6535 2,cw 2 8257 2 0 6259 2,cw 2 8279 2 0 6398 2,cw 2 6468 2 0 6467 2,cw 2 8324 2 0 6518 2,cw 2 6143 2 0 6145 2,cw 2 8311 2 0 6488 2,cw 2 6369 2 0 6371 2]
private def c_947 : List (List CovWitness) := [c_947_c0]
private def c_948_c0 : List CovWitness := [cw 2 6504 2 0 6506 2,cw 2 8253 2 0 6256 2,cw 2 6463 2 0 6471 2,cw 2 8276 2 0 6396 2,cw 0 8220 2 2 8219 2,cw 2 6124 2 0 6125 2,cw 2 8323 2 0 6520 2,cw 2 6360 2 0 6361 2,cw 2 8307 2 0 6494 2]
private def c_948 : List (List CovWitness) := [c_948_c0]
private def c_949_c0 : List CovWitness := [cw 2 6469 2 0 6465 2,cw 2 8258 2 0 6261 2,cw 2 8325 2 0 6516 2,cw 2 8312 2 0 6487 2,cw 0 8226 2 2 8227 2,cw 2 8292 2 0 6443 2,cw 2 6144 2 0 6146 2]
private def c_949 : List (List CovWitness) := [c_949_c0]
private def c_950_c0 : List CovWitness := [cw 2 6426 2 0 6428 2,cw 0 8222 2 2 8221 2,cw 2 8309 2 0 6492 2,cw 2 6126 2 0 6127 2,cw 2 8291 2 0 6445 2]
private def c_950 : List (List CovWitness) := [c_950_c0]
private def c_951_c0 : List CovWitness := [cw 2 6370 2 0 6362 2,cw 2 8313 2 0 6485 2,cw 2 8293 2 0 6441 2,cw 0 8268 2 2 8267 2,cw 2 8280 2 0 6395 2,cw 0 8228 2 2 8229 2]
private def c_951 : List (List CovWitness) := [c_951_c0]
private def c_952_c0 : List CovWitness := [cw 0 8224 2 2 8223 2,cw 2 8278 2 0 6399 2]
private def c_952 : List (List CovWitness) := [c_952_c0]
private def c_953_c0 : List CovWitness := [cw 0 7967 2 3 7962 2,cw 2 8550 1 3 9038 1,cw 0 9038 0 0 8550 2,cw 0 805 2 2 825 2,cw 0 5280 2 0 8544 2,cw 0 2818 2 3 9036 1,cw 0 2958 2 3 9037 1]
private def c_953 : List (List CovWitness) := [c_953_c0]
private def c_954_c0 : List CovWitness := [cw 0 8540 2 0 9044 2,cw 0 857 2 2 846 2,cw 2 7222 2 3 9031 2,cw 2 9030 2 0 9045 2,cw 0 7297 1 0 8515 2]
private def c_954 : List (List CovWitness) := [c_954_c0]
private def c_955_c0 : List CovWitness := [cw 2 4109 1 2 8950 1,cw 0 726 2 2 724 2,cw 2 7216 2 2 8948 1,cw 0 2035 2 2 8947 1]
private def c_955 : List (List CovWitness) := [c_955_c0]
private def c_956_c0 : List CovWitness := [cw 2 2960 1 2 5138 1,cw 2 2046 1 2 5136 1,cw 0 183 2 2 179 2,cw 2 5185 1 2 5122 1,cw 2 1981 1 2 5141 1,cw 0 2002 2 2 5111 1,cw 0 2852 2 2 5112 1,cw 0 3172 2 2 5114 1,cw 2 5350 1 2 5119 1,cw 0 2938 2 2 5113 1]
private def c_956 : List (List CovWitness) := [c_956_c0]
private def c_957_c0 : List CovWitness := [cw 0 7986 2 3 7979 2,cw 0 8788 2 2 7895 2,cw 0 7876 1 2 9040 1,cw 0 811 2 2 814 2]
private def c_957 : List (List CovWitness) := [c_957_c0]
private def c_958_c0 : List CovWitness := [cw 2 9024 1 0 8537 2,cw 2 4240 1 2 7976 2,cw 2 4073 1 2 8007 2,cw 0 741 2 2 728 2,cw 2 8985 1 0 8531 2]
private def c_958 : List (List CovWitness) := [c_958_c0]
private def c_959_c0 : List CovWitness := [cw 0 7988 2 2 7985 2,cw 0 851 2 2 855 2,cw 2 9027 2 2 7974 2,cw 0 8789 2 3 7896 2,cw 0 7296 1 1 8489 2,cw 2 8922 2 3 8041 2]
private def c_959 : List (List CovWitness) := [c_959_c0]
private def c_960_c0 : List CovWitness := [cw 2 2016 1 2 5692 1,cw 2 5186 1 2 5701 1,cw 0 5375 2 2 5690 1,cw 2 5315 1 2 5698 1,cw 0 3177 2 2 5687 1,cw 2 5120 2 2 5689 1]
private def c_960 : List (List CovWitness) := [c_960_c0]
private def c_961_c0 : List CovWitness := [cw 2 4898 2 2 8043 2]
private def c_961 : List (List CovWitness) := [c_961_c0]
private def c_962_c0 : List CovWitness := [cw 0 2809 1 0 2549 1,cw 0 2947 1 0 2551 1,cw 0 2867 1 0 2536 1,cw 0 48 2 2 47 2,cw 0 3288 1 0 2553 1,cw 2 4668 2 0 2528 1,cw 2 5021 2 0 2530 1,cw 2 1669 2 0 2521 1,cw 0 3089 2 0 2526 1,cw 2 4873 2 0 2529 1]
private def c_962 : List (List CovWitness) := [c_962_c0]
private def c_963_c0 : List CovWitness := [cw 0 7981 2 3 7987 2,cw 0 8782 1 0 8810 1,cw 0 617 2 2 616 2]
private def c_963 : List (List CovWitness) := [c_963_c0]
private def c_964_c0 : List CovWitness := [cw 0 2859 1 0 2820 1,cw 0 2520 1 0 2808 1,cw 0 59 2 2 58 2,cw 0 2384 1 0 2817 1,cw 2 4874 2 0 2803 1,cw 2 2063 2 0 2797 1,cw 0 2929 2 0 2799 1,cw 2 5434 2 0 2806 1]
private def c_964 : List (List CovWitness) := [c_964_c0]
private def c_965_c0 : List CovWitness := [cw 0 2856 1 0 2957 1,cw 0 65 2 2 81 2,cw 0 9043 0 0 2962 1,cw 0 3183 1 0 2959 1,cw 2 4875 2 0 2937 1,cw 0 3263 2 0 2932 1,cw 2 5113 2 0 2938 1]
private def c_965 : List (List CovWitness) := [c_965_c0]
private def c_966_c0 : List CovWitness := [cw 2 4071 1 2 7989 2,cw 2 8953 1 2 9025 1,cw 0 765 2 2 742 2,cw 0 5394 2 0 8559 2,cw 2 8881 2 2 8053 2]
private def c_966 : List (List CovWitness) := [c_966_c0]
private def c_967_c0 : List CovWitness := [cw 0 5387 2 0 8561 2]
private def c_967 : List (List CovWitness) := [c_967_c0]
private def c_968_c0 : List CovWitness := [cw 0 3292 1 0 2855 1,cw 2 5112 2 0 2852 1,cw 2 5435 2 0 2854 1,cw 0 3165 2 0 2848 1]
private def c_968 : List (List CovWitness) := [c_968_c0]
private def c_969_c0 : List CovWitness := [cw 0 9044 0 1 8540 1,cw 2 7875 1 1 8539 1,cw 0 505 2 2 504 2]
private def c_969 : List (List CovWitness) := [c_969_c0]
private def c_970_c0 : List CovWitness := [cw 0 7928 2 3 7930 2,cw 0 775 2 2 773 2,cw 0 9045 0 3 9030 1]
private def c_970 : List (List CovWitness) := [c_970_c0]
private def c_971_c0 : List CovWitness := [cw 0 4066 1 0 4247 1,cw 0 126 2 2 903 2]
private def c_971 : List (List CovWitness) := [c_971_c0]
private def c_972_c0 : List CovWitness := [cw 0 990 2 2 1321 2]
private def c_972 : List (List CovWitness) := [c_972_c0]
private def c_973_c0 : List CovWitness := [cw 0 8946 1 0 4115 1,cw 0 7286 2 0 4061 1,cw 0 7278 2 0 4060 1,cw 2 7211 2 0 4059 1,cw 0 4120 1 0 4055 1,cw 2 5115 2 0 4046 1,cw 0 8979 1 0 4118 1,cw 2 5500 2 0 4051 1,cw 0 9046 0 0 4119 1,cw 0 4296 2 0 4041 1]
private def c_973 : List (List CovWitness) := [c_973_c0]
private def c_974_c0 : List CovWitness := [cw 0 7369 1 0 9049 2,cw 2 8781 1 1 9041 2,cw 0 9028 1 1 9039 2,cw 0 844 2 2 863 2,cw 2 8817 1 1 9053 2,cw 2 3901 2 0 8452 2,cw 2 1755 2 0 8455 2]
private def c_974 : List (List CovWitness) := [c_974_c0]
private def c_975_c0 : List CovWitness := [cw 2 2017 1 2 7998 2,cw 2 7854 2 2 9034 2,cw 0 1313 2 2 1315 2,cw 0 2054 2 0 9051 2]
private def c_975 : List (List CovWitness) := [c_975_c0]
private def c_976_c0 : List CovWitness := [cw 2 8855 2 2 8083 2]
private def c_976 : List (List CovWitness) := [c_976_c0]
private def c_977 : List (List CovWitness) := []
private def c_978_c0 : List CovWitness := [cw 0 792 2 2 787 2,cw 2 6281 2 0 5900 2]
private def c_978 : List (List CovWitness) := [c_978_c0]
private def c_979_c0 : List CovWitness := [cw 0 7049 2 2 7823 2,cw 2 7382 2 2 8107 2,cw 0 870 2 2 865 2,cw 2 6282 2 0 5901 2,cw 0 1537 2 2 1536 2,cw 2 3646 2 3 8115 2]
private def c_979 : List (List CovWitness) := [c_979_c0]
private def c_980_c0 : List CovWitness := [cw 0 766 2 2 767 2]
private def c_980 : List (List CovWitness) := [c_980_c0]
private def c_981_c0 : List CovWitness := [cw 0 227 2 2 882 2]
private def c_981 : List (List CovWitness) := [c_981_c0]
private def c_982_c0 : List CovWitness := [cw 2 7582 2 0 7584 2,cw 2 7381 2 2 8106 2,cw 0 835 2 2 830 2]
private def c_982 : List (List CovWitness) := [c_982_c0]
private def c_983 : List (List CovWitness) := []
private def c_984_c0 : List CovWitness := [cw 0 3626 1 2 7822 2,cw 2 7383 2 2 8108 2,cw 0 908 2 2 907 2]
private def c_984 : List (List CovWitness) := [c_984_c0]
private def c_985_c0 : List CovWitness := [cw 0 7047 2 2 7824 2,cw 0 794 2 2 793 2]
private def c_985 : List (List CovWitness) := [c_985_c0]
private def c_986_c0 : List CovWitness := [cw 0 6914 1 0 6892 1,cw 0 289 2 2 871 2]
private def c_986 : List (List CovWitness) := [c_986_c0]
private def c_987_c0 : List CovWitness := [cw 0 9050 0 0 2050 1,cw 0 3275 1 0 2049 1,cw 0 5076 1 0 2053 1,cw 0 30 2 2 29 2,cw 2 9002 2 0 2040 1,cw 0 9051 0 0 2054 1,cw 2 5111 2 0 2002 1,cw 0 3039 1 0 1997 1,cw 0 3247 1 0 2057 1,cw 0 3194 1 0 2013 1,cw 0 9052 0 0 2058 1]
private def c_987 : List (List CovWitness) := [c_987_c0]
private def c_988_c0 : List CovWitness := [cw 2 7842 2 0 8549 1,cw 0 5594 2 0 8548 1,cw 2 8880 2 2 8055 2]
private def c_988 : List (List CovWitness) := [c_988_c0]
private def c_989_c0 : List CovWitness := [cw 0 889 2 2 897 2,cw 0 4119 2 0 9046 2,cw 0 2962 2 0 9043 2]
private def c_989 : List (List CovWitness) := [c_989_c0]
private def c_990_c0 : List CovWitness := [cw 0 8555 1 2 7843 2,cw 0 2044 2 2 9035 1,cw 2 4691 2 2 8028 2,cw 2 5474 2 2 8058 2]
private def c_990 : List (List CovWitness) := [c_990_c0]
private def c_991 : List (List CovWitness) := []
private def c_992_c0 : List CovWitness := [cw 0 3037 1 0 3266 1,cw 0 3240 1 0 3277 1,cw 0 3179 1 0 3280 1]
private def c_992 : List (List CovWitness) := [c_992_c0]
private def c_993_c0 : List CovWitness := [cw 0 8817 2 2 9053 1,cw 0 2050 2 0 9050 2]
private def c_993 : List (List CovWitness) := [c_993_c0]
private def c_994 : List (List CovWitness) := []
private def c_995 : List (List CovWitness) := []
private def c_996_c0 : List CovWitness := [cw 0 9054 0 2 7370 1,cw 0 7006 2 2 7032 2,cw 0 7060 2 2 7073 2,cw 0 9055 0 3 7371 1]
private def c_996 : List (List CovWitness) := [c_996_c0]
private def c_997_c0 : List CovWitness := [cw 2 3648 1 2 3621 1,cw 0 6990 2 2 3624 1]
private def c_997 : List (List CovWitness) := [c_997_c0]
private def c_998 : List (List CovWitness) := []
private def c_999_c0 : List CovWitness := [cw 0 7015 2 2 7029 2]
private def c_999 : List (List CovWitness) := [c_999_c0]
private def c_1000_c0 : List CovWitness := [cw 0 6993 2 2 6912 1]
private def c_1000 : List (List CovWitness) := [c_1000_c0]
private def c_1001 : List (List CovWitness) := []
private def c_1002 : List (List CovWitness) := []
private def c_1003 : List (List CovWitness) := []
private def c_1004_c0 : List CovWitness := [cw 2 7204 2 0 8710 2,cw 2 9041 1 0 8781 2,cw 2 9039 1 2 9028 2,cw 2 9049 1 2 7369 2,cw 0 2794 2 3 9047 1,cw 0 3293 2 3 9048 1]
private def c_1004 : List (List CovWitness) := [c_1004_c0]
private def c_1005_c0 : List CovWitness := [cw 2 9042 1 0 7877 1,cw 2 7182 2 0 7866 1]
private def c_1005 : List (List CovWitness) := [c_1005_c0]
private def c_1006_c0 : List CovWitness := [cw 0 8806 1 0 8784 1,cw 2 7188 2 0 8720 2,cw 0 8712 2 2 7199 2,cw 0 9056 0 1 8783 1]
private def c_1006 : List (List CovWitness) := [c_1006_c0]
private def c_1007_c0 : List CovWitness := [cw 2 7206 2 1 8722 2,cw 0 7284 2 3 7282 2,cw 2 9029 2 2 9057 1,cw 0 7298 1 0 8755 2]
private def c_1007 : List (List CovWitness) := [c_1007_c0]
private def c_1008_c0 : List CovWitness := [cw 2 7193 2 0 8716 2,cw 0 1977 2 2 8943 1]
private def c_1008 : List (List CovWitness) := [c_1008_c0]
private def c_1009_c0 : List CovWitness := [cw 2 5180 1 2 5067 1,cw 0 1966 2 2 5063 1,cw 2 4722 2 2 5064 1]
private def c_1009 : List (List CovWitness) := [c_1009_c0]
private def c_1010_c0 : List CovWitness := [cw 0 8721 2 2 7202 2]
private def c_1010 : List (List CovWitness) := [c_1010_c0]
private def c_1011_c0 : List CovWitness := [cw 2 8986 1 2 8954 1]
private def c_1011 : List (List CovWitness) := [c_1011_c0]
private def c_1012_c0 : List CovWitness := [cw 2 5349 1 2 5175 1]
private def c_1012 : List (List CovWitness) := [c_1012_c0]
private def c_1013_c0 : List CovWitness := [cw 0 8783 2 1 9056 2,cw 0 7299 1 1 8831 2,cw 2 8926 2 3 7263 2]
private def c_1013 : List (List CovWitness) := [c_1013_c0]
private def c_1014_c0 : List CovWitness := [cw 0 2785 1 0 2516 1,cw 2 5608 2 0 2514 1]
private def c_1014 : List (List CovWitness) := [c_1014_c0]
private def c_1015_c0 : List CovWitness := [cw 0 8713 2 2 7200 2]
private def c_1015 : List (List CovWitness) := [c_1015_c0]
private def c_1016 : List (List CovWitness) := []
private def c_1017 : List (List CovWitness) := []
private def c_1018_c0 : List CovWitness := [cw 2 8887 2 2 7349 2]
private def c_1018 : List (List CovWitness) := [c_1018_c0]
private def c_1019_c0 : List CovWitness := [cw 0 2387 1 0 2792 1,cw 2 5609 2 0 2783 1,cw 2 2112 2 0 2778 1,cw 0 3283 2 0 2779 1,cw 2 4720 2 0 2780 1]
private def c_1019 : List (List CovWitness) := [c_1019_c0]
private def c_1020_c0 : List CovWitness := [cw 0 9060 0 0 3294 1,cw 2 5610 2 0 3285 1]
private def c_1020 : List (List CovWitness) := [c_1020_c0]
private def c_1021_c0 : List CovWitness := [cw 0 3294 2 0 9060 2]
private def c_1021 : List (List CovWitness) := [c_1021_c0]
private def c_1022_c0 : List CovWitness := [cw 2 1777 2 0 2369 1,cw 2 2111 2 0 2370 1]
private def c_1022 : List (List CovWitness) := [c_1022_c0]
private def c_1023_c0 : List CovWitness := [cw 0 8510 1 2 7326 2]
private def c_1023 : List (List CovWitness) := [c_1023_c0]
private def c_1024_c0 : List CovWitness := [cw 2 9057 2 3 9029 1]
private def c_1024 : List (List CovWitness) := [c_1024_c0]
private def c_1025_c0 : List CovWitness := [cw 2 5188 2 0 9059 2]
private def c_1025 : List (List CovWitness) := [c_1025_c0]
private def c_1026_c0 : List CovWitness := [cw 0 9054 2 2 7370 2,cw 2 3947 2 0 8701 2,cw 2 3520 2 1 8241 2,cw 2 1811 2 0 8702 2]
private def c_1026 : List (List CovWitness) := [c_1026_c0]
private def c_1027_c0 : List CovWitness := [cw 0 9055 2 2 7371 2]
private def c_1027 : List (List CovWitness) := [c_1027_c0]
private def c_1028_c0 : List CovWitness := [cw 2 6357 2 0 6358 2]
private def c_1028 : List (List CovWitness) := [c_1028_c0]
private def c_1029_c0 : List CovWitness := [cw 2 6367 2 0 6368 2,cw 2 6692 2 0 8611 2,cw 0 1304 2 2 1305 2,cw 2 3521 2 0 8242 2]
private def c_1029 : List (List CovWitness) := [c_1029_c0]
private def c_1030 : List (List CovWitness) := []
private def c_1031 : List (List CovWitness) := []
private def c_1032_c0 : List CovWitness := [cw 2 3518 2 0 8240 2]
private def c_1032 : List (List CovWitness) := [c_1032_c0]
private def c_1033 : List (List CovWitness) := []
private def c_1034 : List (List CovWitness) := []
private def c_1035 : List (List CovWitness) := []
private def c_1036 : List (List CovWitness) := []
private def c_1037_c0 : List CovWitness := [cw 2 5063 2 0 1966 1]
private def c_1037 : List (List CovWitness) := [c_1037_c0]
private def c_1038 : List (List CovWitness) := []
private def c_1039 : List (List CovWitness) := []
private def c_1040 : List (List CovWitness) := []
private def c_1041_c0 : List CovWitness := [cw 0 8375 2 2 6606 2]
private def c_1041 : List (List CovWitness) := [c_1041_c0]
private def c_1042 : List (List CovWitness) := []
private def c_1043_c0 : List CovWitness := [cw 2 6254 2 0 8254 2,cw 2 8326 2 0 8327 2,cw 2 6393 2 0 8277 2,cw 2 8314 2 0 8319 2]
private def c_1043 : List (List CovWitness) := [c_1043_c0]
private def c_1044_c0 : List CovWitness := [cw 2 8316 2 0 8318 2,cw 2 6255 2 0 8255 2,cw 2 8296 2 0 8300 2]
private def c_1044 : List (List CovWitness) := [c_1044_c0]
private def c_1045_c0 : List CovWitness := [cw 2 8299 2 0 8298 2,cw 2 6260 2 0 8259 2]
private def c_1045 : List (List CovWitness) := [c_1045_c0]
private def c_1046_c0 : List CovWitness := [cw 2 8284 2 0 8285 2]
private def c_1046 : List (List CovWitness) := [c_1046_c0]
private def c_1047 : List (List CovWitness) := []
private def c_1048_c0 : List CovWitness := [cw 2 4296 1 2 4041 2,cw 2 906 2 0 128 2]
private def c_1048 : List (List CovWitness) := [c_1048_c0]
private def c_1049 : List (List CovWitness) := []
private def c_1050 : List (List CovWitness) := []
private def c_1051 : List (List CovWitness) := []
private def c_1052_c0 : List CovWitness := [cw 0 2026 2 0 8815 1]
private def c_1052 : List (List CovWitness) := [c_1052_c0]
private def c_1053_c0 : List CovWitness := [cw 0 1996 2 0 4294 1]
private def c_1053 : List (List CovWitness) := [c_1053_c0]
private def c_1054_c0 : List CovWitness := [cw 0 1453 2 2 1450 2,cw 2 1722 2 0 8464 2]
private def c_1054 : List (List CovWitness) := [c_1054_c0]
private def c_1055_c0 : List CovWitness := [cw 0 3750 2 2 3751 2]
private def c_1055 : List (List CovWitness) := [c_1055_c0]
private def c_1056 : List (List CovWitness) := []
private def c_1057_c0 : List CovWitness := [cw 2 5364 2 2 3432 2,cw 0 3982 2 2 1871 2]
private def c_1057 : List (List CovWitness) := [c_1057_c0]
private def c_1058 : List (List CovWitness) := []
private def c_1059_c0 : List CovWitness := [cw 0 8918 2 2 4973 2]
private def c_1059 : List (List CovWitness) := [c_1059_c0]
private def c_1060_c0 : List CovWitness := [cw 0 8916 2 2 4965 2,cw 0 1922 2 2 1944 2]
private def c_1060 : List (List CovWitness) := [c_1060_c0]
private def c_1061 : List (List CovWitness) := []
private def c_1062 : List (List CovWitness) := []
private def c_1063_c0 : List CovWitness := [cw 2 2732 2 2 5323 2,cw 2 3085 2 2 5514 2,cw 0 5254 2 2 5239 2]
private def c_1063 : List (List CovWitness) := [c_1063_c0]
private def c_1064 : List (List CovWitness) := []
private def c_1065 : List (List CovWitness) := []
private def c_1066_c0 : List CovWitness := [cw 2 2733 2 2 5324 2,cw 2 2591 2 2 5291 2,cw 0 1955 2 2 1905 2,cw 2 3337 2 2 5307 2]
private def c_1066 : List (List CovWitness) := [c_1066_c0]
private def c_1067 : List (List CovWitness) := []
private def c_1068 : List (List CovWitness) := []
private def c_1069 : List (List CovWitness) := []
private def c_1070 : List (List CovWitness) := []
private def c_1071_c0 : List CovWitness := [cw 2 5333 2 2 4356 2]
private def c_1071 : List (List CovWitness) := [c_1071_c0]
private def c_1072 : List (List CovWitness) := []
private def c_1073_c0 : List CovWitness := [cw 0 3188 1 0 2648 1,cw 2 5332 2 0 2646 1]
private def c_1073 : List (List CovWitness) := [c_1073_c0]
private def c_1074 : List (List CovWitness) := []
private def c_1075_c0 : List CovWitness := [cw 2 861 2 0 326 2]
private def c_1075 : List (List CovWitness) := [c_1075_c0]
private def c_1076 : List (List CovWitness) := []
private def c_1077 : List (List CovWitness) := []
private def c_1078 : List (List CovWitness) := []
private def c_1079_c0 : List CovWitness := [cw 0 3169 1 0 3241 1]
private def c_1079 : List (List CovWitness) := [c_1079_c0]
private def c_1080 : List (List CovWitness) := []
private def c_1081 : List (List CovWitness) := []
private def c_1082 : List (List CovWitness) := []
private def c_1083_c0 : List CovWitness := [cw 2 5687 2 0 3177 1,cw 2 5114 2 0 3172 1,cw 2 5212 2 0 3173 1]
private def c_1083 : List (List CovWitness) := [c_1083_c0]
private def c_1084 : List (List CovWitness) := []
private def c_1085_c0 : List CovWitness := [cw 0 8542 1 2 5352 2]
private def c_1085 : List (List CovWitness) := [c_1085_c0]
private def c_1086_c0 : List CovWitness := [cw 0 9061 0 2 5357 2,cw 0 5357 1 2 9061 1,cw 2 3465 2 2 5749 2]
private def c_1086 : List (List CovWitness) := [c_1086_c0]
private def c_1087 : List (List CovWitness) := []
private def c_1088_c0 : List CovWitness := [cw 0 2695 2 2 2667 2,cw 2 5369 2 2 3443 2]
private def c_1088 : List (List CovWitness) := [c_1088_c0]
private def c_1089 : List (List CovWitness) := []
private def c_1090_c0 : List CovWitness := [cw 0 2889 2 2 2905 2]
private def c_1090 : List (List CovWitness) := [c_1090_c0]
private def c_1091 : List (List CovWitness) := []
private def c_1092 : List (List CovWitness) := []

def covShard07 : List (Nat × List (List CovWitness)) := [
  (860,c_860),
  (861,c_861),
  (862,c_862),
  (863,c_863),
  (864,c_864),
  (865,c_865),
  (866,c_866),
  (867,c_867),
  (868,c_868),
  (869,c_869),
  (870,c_870),
  (871,c_871),
  (872,c_872),
  (873,c_873),
  (874,c_874),
  (875,c_875),
  (876,c_876),
  (877,c_877),
  (878,c_878),
  (879,c_879),
  (880,c_880),
  (881,c_881),
  (882,c_882),
  (883,c_883),
  (884,c_884),
  (885,c_885),
  (886,c_886),
  (887,c_887),
  (888,c_888),
  (889,c_889),
  (890,c_890),
  (891,c_891),
  (892,c_892),
  (893,c_893),
  (894,c_894),
  (895,c_895),
  (896,c_896),
  (897,c_897),
  (898,c_898),
  (899,c_899),
  (900,c_900),
  (901,c_901),
  (902,c_902),
  (903,c_903),
  (904,c_904),
  (905,c_905),
  (906,c_906),
  (907,c_907),
  (908,c_908),
  (909,c_909),
  (910,c_910),
  (911,c_911),
  (912,c_912),
  (913,c_913),
  (914,c_914),
  (915,c_915),
  (916,c_916),
  (917,c_917),
  (918,c_918),
  (919,c_919),
  (920,c_920),
  (921,c_921),
  (922,c_922),
  (923,c_923),
  (924,c_924),
  (925,c_925),
  (926,c_926),
  (927,c_927),
  (928,c_928),
  (929,c_929),
  (930,c_930),
  (931,c_931),
  (932,c_932),
  (933,c_933),
  (934,c_934),
  (935,c_935),
  (936,c_936),
  (937,c_937),
  (938,c_938),
  (939,c_939),
  (940,c_940),
  (941,c_941),
  (942,c_942),
  (943,c_943),
  (944,c_944),
  (945,c_945),
  (946,c_946),
  (947,c_947),
  (948,c_948),
  (949,c_949),
  (950,c_950),
  (951,c_951),
  (952,c_952),
  (953,c_953),
  (954,c_954),
  (955,c_955),
  (956,c_956),
  (957,c_957),
  (958,c_958),
  (959,c_959),
  (960,c_960),
  (961,c_961),
  (962,c_962),
  (963,c_963),
  (964,c_964),
  (965,c_965),
  (966,c_966),
  (967,c_967),
  (968,c_968),
  (969,c_969),
  (970,c_970),
  (971,c_971),
  (972,c_972),
  (973,c_973),
  (974,c_974),
  (975,c_975),
  (976,c_976),
  (977,c_977),
  (978,c_978),
  (979,c_979),
  (980,c_980),
  (981,c_981),
  (982,c_982),
  (983,c_983),
  (984,c_984),
  (985,c_985),
  (986,c_986),
  (987,c_987),
  (988,c_988),
  (989,c_989),
  (990,c_990),
  (991,c_991),
  (992,c_992),
  (993,c_993),
  (994,c_994),
  (995,c_995),
  (996,c_996),
  (997,c_997),
  (998,c_998),
  (999,c_999),
  (1000,c_1000),
  (1001,c_1001),
  (1002,c_1002),
  (1003,c_1003),
  (1004,c_1004),
  (1005,c_1005),
  (1006,c_1006),
  (1007,c_1007),
  (1008,c_1008),
  (1009,c_1009),
  (1010,c_1010),
  (1011,c_1011),
  (1012,c_1012),
  (1013,c_1013),
  (1014,c_1014),
  (1015,c_1015),
  (1016,c_1016),
  (1017,c_1017),
  (1018,c_1018),
  (1019,c_1019),
  (1020,c_1020),
  (1021,c_1021),
  (1022,c_1022),
  (1023,c_1023),
  (1024,c_1024),
  (1025,c_1025),
  (1026,c_1026),
  (1027,c_1027),
  (1028,c_1028),
  (1029,c_1029),
  (1030,c_1030),
  (1031,c_1031),
  (1032,c_1032),
  (1033,c_1033),
  (1034,c_1034),
  (1035,c_1035),
  (1036,c_1036),
  (1037,c_1037),
  (1038,c_1038),
  (1039,c_1039),
  (1040,c_1040),
  (1041,c_1041),
  (1042,c_1042),
  (1043,c_1043),
  (1044,c_1044),
  (1045,c_1045),
  (1046,c_1046),
  (1047,c_1047),
  (1048,c_1048),
  (1049,c_1049),
  (1050,c_1050),
  (1051,c_1051),
  (1052,c_1052),
  (1053,c_1053),
  (1054,c_1054),
  (1055,c_1055),
  (1056,c_1056),
  (1057,c_1057),
  (1058,c_1058),
  (1059,c_1059),
  (1060,c_1060),
  (1061,c_1061),
  (1062,c_1062),
  (1063,c_1063),
  (1064,c_1064),
  (1065,c_1065),
  (1066,c_1066),
  (1067,c_1067),
  (1068,c_1068),
  (1069,c_1069),
  (1070,c_1070),
  (1071,c_1071),
  (1072,c_1072),
  (1073,c_1073),
  (1074,c_1074),
  (1075,c_1075),
  (1076,c_1076),
  (1077,c_1077),
  (1078,c_1078),
  (1079,c_1079),
  (1080,c_1080),
  (1081,c_1081),
  (1082,c_1082),
  (1083,c_1083),
  (1084,c_1084),
  (1085,c_1085),
  (1086,c_1086),
  (1087,c_1087),
  (1088,c_1088),
  (1089,c_1089),
  (1090,c_1090),
  (1091,c_1091),
  (1092,c_1092)
]

set_option maxRecDepth 4000 in
theorem covShard07_ok : checkCycleCoverageShard 9062 genuineAdjTree allCyclesTree covShard07 = true := by decide +kernel
theorem covShard07_keys : covShard07.map Prod.fst = List.range' 860 233 := by decide +kernel
end HGM.Lorentzian.PoincareCertificates
