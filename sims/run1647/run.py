# run 1647 driver: runs every part in order (each part prints its results; see lab_notes.md)
import subprocess, sys
py='<local-path>'
for part in ['t1','t2','scan','scanB','scanE','handtest','handscale2','handodd','vecwalk']:
    print('=====',part); subprocess.run([py,'<local-path>'%part],env={'OMP_NUM_THREADS':'2','PATH':'/usr/bin:/bin'})
