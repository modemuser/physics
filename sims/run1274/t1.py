from common import *
import pickle
S, keys = all_states(True)
S0, keys0 = all_states(False)
pickle.dump((S, keys, S0, keys0), open(os.path.join(HERE,'states.pkl'),'wb'))
print('latch-off support sizes', Counter(int((abs(S0[c])>1e-9).sum()) for c in range(256)))
print('latch-on support sizes', Counter(int((abs(S[c])>1e-9).sum()) for c in range(256)))
print('renders', len(set(keys)))
