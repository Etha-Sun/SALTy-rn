#!/usr/bin/env python3
import os,resource,sys
mem=int(sys.argv[1])*1024**3
resource.setrlimit(resource.RLIMIT_AS,(mem,mem))
os.execvp(sys.argv[2],sys.argv[2:])
